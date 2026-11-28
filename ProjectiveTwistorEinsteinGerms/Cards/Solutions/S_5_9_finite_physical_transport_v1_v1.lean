module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_finite_physical_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_isometry_geodesic_tractor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_5_9_finite_physical_transport_v1` (Block I-C Card C3b)

Constructs the jointly analytic canonical tractor bundle identification
`bundleToPhysical ε i w = (trFrameMat (F_hit ε (hitBase c w')))⁻¹ * (A_tr ε (hitBase c w') (canonDir (F_hit ε) c w') (affineOrigin ε i w))⁻¹ * trFrameMat (p59FderivMatrix (toNormal ε) (rayPoint ε i w 0))`
and establishes all clauses of the restored v9 `IsFinitePhysicalRayTransport P Λ C D L A R`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

/-! ### Part 1: Opaque jet-calculus, matrix & analyticity helpers -/

private theorem c3b_jt_congr (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc M f = jetTrunc M g :=
  jetCalc.1.2.1 M h

private theorem c3b_jt_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) : jetTrunc M (fun _ : ℂ => (0 : ℂ)) = 0 :=
  jetCalc.1.2.2.2.1 M

private theorem c3b_jt_one (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) : jetTrunc M (fun _ : ℂ => (1 : ℂ)) = 1 :=
  jetCalc.1.2.2.2.2.1 M

private theorem c3b_jt_add (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  jetCalc.1.2.2.2.2.2.1 M hf hg

private theorem c3b_jt_mul (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  jetCalc.1.2.2.2.2.2.2.1 M hf hg

private theorem c3b_jt_neg (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc M (fun ε => -f ε) = -jetTrunc M f :=
  jetCalc.1.2.2.2.2.2.2.2.1 M hf

private theorem c3b_jt_sub (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g :=
  jetCalc.1.2.2.2.2.2.2.2.2.1 M hf hg

private theorem c3b_jt_sum (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.1 M s f hf

private theorem c3b_jt_eq_iff (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) (f g : ℂ → ℂ) :
    jetTrunc M f = jetTrunc M g ↔ ∀ k, k ≤ M → ampTaylorCoeff f k = ampTaylorCoeff g k :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 M f g

private theorem c3b_jt_param_deriv (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {p₀ : E × ℂ} (hF : AnalyticAt ℂ F p₀) :
    AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2) p₀ :=
  jetCalc.2.1.2.1 hF

private theorem c3b_jt_comp_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) (H : ℂ × (ι → ℂ) → ℂ) (Y : ℂ → ι → ℂ)
    (hH : AnalyticAt ℂ H (0, Y 0)) (hY : ∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (h0 : ∀ᶠ y in 𝓝 (Y 0), jetTrunc M (fun ε => H (ε, y)) = 0) :
    jetTrunc M (fun ε => H (ε, Y ε)) = 0 :=
  jetCalc.2.1.2.2.2.2.2.2.2.1 M H Y hH hY h0

private theorem c3b_jt_comp_zero_1d (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) (H : ℂ × ℂ → ℂ) (τ : ℂ → ℂ)
    (hH : AnalyticAt ℂ H (0, τ 0)) (hτ : AnalyticAt ℂ τ 0)
    (h0 : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => H (ε, t)) = 0) :
    jetTrunc M (fun ε => H (ε, τ ε)) = 0 :=
  jetCalc.2.1.2.2.2.2.2.2.2.2.1 M H τ hH hτ h0

private theorem c3b_residue_jetTrunc (M : ℕ) (f : ℂ → ℂ) : residue M (jetTrunc M f) = f 0 := by
  unfold jetTrunc jetTruncPoly
  rw [residue_mk, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range M,
      (Polynomial.C (ampTaylorCoeff f (k + 1)) * Polynomial.X ^ (k + 1)).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hrest, zero_add]
  simp [ampTaylorCoeff]

private theorem c3b_mem_ball_zero {E : Type*} [SeminormedAddCommGroup E] {x : E} {r : ℝ} :
    x ∈ Metric.ball (0 : E) r ↔ ‖x‖ < r := by
  rw [Metric.mem_ball, dist_zero_right]

private theorem c3b_snd_fst {α β γ : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    [NormedAddCommGroup β] [NormedSpace ℂ β] [NormedAddCommGroup γ] [NormedSpace ℂ γ]
    (p : α × β × γ) : AnalyticAt ℂ (fun u : α × β × γ => u.2.1) p :=
  analyticAt_fst.comp analyticAt_snd

private theorem c3b_snd_snd {α β γ : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    [NormedAddCommGroup β] [NormedSpace ℂ β] [NormedAddCommGroup γ] [NormedSpace ℂ γ]
    (p : α × β × γ) : AnalyticAt ℂ (fun u : α × β × γ => u.2.2) p :=
  analyticAt_snd.comp analyticAt_snd

private theorem c3b_jt_eval_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) {f g : ℂ → ℂ} (h : jetTrunc M f = jetTrunc M g) : f 0 = g 0 := by
  have h0 := (c3b_jt_eq_iff jetCalc M f g).1 h 0 (Nat.zero_le M)
  simpa [ampTaylorCoeff] using h0

private theorem c3b_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : AnalyticAt ℂ g y) (hf : AnalyticAt ℂ f x) (hy : f x = y := by rfl) :
    AnalyticAt ℂ (fun u => g (f u)) x :=
  (hy ▸ hg).comp hf

private theorem c3b_fst_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F} {y : E}
    (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun p : ℂ × E => f p.1) (0, y) :=
  c3b_comp hf (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × E => p.1) (0, y)) rfl

private theorem c3b_slice_eps {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : ℂ × E → G} {y : E} (hF : AnalyticAt ℂ F (0, y)) :
    AnalyticAt ℂ (fun ε => F (ε, y)) 0 :=
  c3b_comp hF (analyticAt_id.prod analyticAt_const) rfl

private theorem c3b_slice_x {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {H : E × F → G} {a : E} {b : F} (hH : AnalyticAt ℂ H (a, b)) :
    AnalyticAt ℂ (fun y => H (a, y)) b :=
  c3b_comp hH (analyticAt_const.prod analyticAt_id) rfl

private theorem c3b_slice_curve {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : ℂ × E → G} {γ : ℂ → E} {y : E}
    (hF : AnalyticAt ℂ F (0, y)) (hγ : AnalyticAt ℂ γ 0) (hy : γ 0 = y := by rfl) :
    AnalyticAt ℂ (fun ε => F (ε, γ ε)) 0 :=
  c3b_comp hF (analyticAt_id.prod hγ) (by simp [hy])

private theorem c3b_proj_an {ι : Type} [Fintype ι] (a : ι) {x : ι → ℂ} :
    AnalyticAt ℂ (fun v : ι → ℂ => v a) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).analyticAt x

private theorem c3b_deriv_apply {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {t : ℂ}
    (hf : DifferentiableAt ℂ f t) (a : ι) :
    deriv (fun s => f s a) t = deriv f t a :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

private theorem c3b_fderiv_apply {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {f : E → ι → ℂ} {x v : E} (hf : DifferentiableAt ℂ f x) (a : ι) :
    fderiv ℂ (fun y => f y a) x v = fderiv ℂ f x v a :=
  congrArg (fun L : E →L[ℂ] ℂ => L v)
    (HasFDerivAt.comp x (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).hasFDerivAt hf.hasFDerivAt).fderiv

private theorem c3b_jt_comp_eq_1d (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (M : ℕ) (F G : ℂ × ℂ → ℂ) (τ : ℂ → ℂ) (t₀ : ℂ) (hτ0 : τ 0 = t₀)
    (hF : AnalyticAt ℂ F (0, t₀)) (hG : AnalyticAt ℂ G (0, t₀)) (hτ : AnalyticAt ℂ τ 0)
    (heq : ∀ᶠ t in 𝓝 t₀, jetTrunc M (fun ε => F (ε, t)) = jetTrunc M (fun ε => G (ε, t))) :
    jetTrunc M (fun ε => F (ε, τ ε)) = jetTrunc M (fun ε => G (ε, τ ε)) := by
  subst hτ0
  have h0 : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => F (ε, t) - G (ε, t)) = 0 := by
    filter_upwards [heq, (continuousAt_const.prodMk continuousAt_id).eventually hF.eventually_analyticAt,
      (continuousAt_const.prodMk continuousAt_id).eventually hG.eventually_analyticAt] with t ht hFt hGt
    dsimp only [id] at hFt hGt
    rw [c3b_jt_sub jetCalc M (c3b_slice_eps hFt) (c3b_slice_eps hGt), ht, sub_self]
  have hsub := c3b_jt_comp_zero_1d jetCalc M (fun p => F p - G p) τ (hF.fun_sub hG) hτ h0
  rw [c3b_jt_sub jetCalc M (c3b_slice_curve hF hτ) (c3b_slice_curve hG hτ)] at hsub
  exact sub_eq_zero.1 hsub

private theorem c3b_jt_comp_eq_vec (jetCalc : T_5_ft14_step_jet_calculus_v1)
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
    rw [c3b_jt_sub jetCalc M (c3b_slice_eps hFy) (c3b_slice_eps hGy), hy, sub_self]
  have hsub := c3b_jt_comp_zero jetCalc M (fun p => F p - G p) Y (hF.fun_sub hG) hY h0
  have hYp : AnalyticAt ℂ Y 0 := AnalyticAt.pi hY
  rw [c3b_jt_sub jetCalc M (c3b_slice_curve hF hYp) (c3b_slice_curve hG hYp)] at hsub
  exact sub_eq_zero.1 hsub

private theorem c3b_analyticAt_mulVec {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {M : E → Matrix ι ι ℂ} {v : E → ι → ℂ} {p₀ : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun u => M u a b) p₀)
    (hv : ∀ b, AnalyticAt ℂ (fun u => v u b) p₀) (a : ι) :
    AnalyticAt ℂ (fun u => (M u).mulVec (v u) a) p₀ := by
  have hsum : AnalyticAt ℂ (fun u => ∑ b : ι, M u a b * v u b) p₀ :=
    Finset.analyticAt_fun_sum Finset.univ fun b _ => (hM a b).fun_mul (hv b)
  exact hsum.congr (Filter.Eventually.of_forall fun u => by simp [Matrix.mulVec, dotProduct])

private theorem c3b_analyticAt_matMul {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {A B : E → Matrix ι ι ℂ} {p₀ : E}
    (hA : ∀ a b, AnalyticAt ℂ (fun u => A u a b) p₀)
    (hB : ∀ a b, AnalyticAt ℂ (fun u => B u a b) p₀) (a b : ι) :
    AnalyticAt ℂ (fun u => (A u * B u) a b) p₀ := by
  have hsum : AnalyticAt ℂ (fun u => ∑ k : ι, A u a k * B u k b) p₀ :=
    Finset.analyticAt_fun_sum Finset.univ fun k _ => (hA a k).fun_mul (hB k b)
  exact hsum.congr (Filter.Eventually.of_forall fun u => by simp [Matrix.mul_apply])

private theorem c3b_analyticAt_Fhit_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η R_hit : ℝ} {F_hit : ℂ → Point → Matrix Index Index ℂ}
    (hF_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    {e : E → ℂ} {y : E → Point} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hy : AnalyticAt ℂ y p₀) (hy0 : ‖y p₀‖ < R_hit) (a b : Index) :
    AnalyticAt ℂ (fun u => F_hit (e u) (y u) a b) p₀ :=
  c3b_comp (hF_an a b (0, y p₀) ⟨Metric.mem_ball_self hη, c3b_mem_ball_zero.2 hy0⟩)
    (he.prod hy) (Prod.ext he0 rfl)

private theorem c3b_analyticAt_toNormal_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η ρ₀ : ℝ} {toNormal : ℂ → MPt → MPt}
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    {e : E → ℂ} {x : E → MPt} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hx : AnalyticAt ℂ x p₀) (hx0 : x p₀ ∈ Metric.ball (0 : MPt) ρ₀) :
    AnalyticAt ℂ (fun u => toNormal (e u) (x u)) p₀ :=
  c3b_comp (htoNormal_an (0, x p₀) ⟨Metric.mem_ball_self hη, hx0⟩)
    (he.prod hx) (Prod.ext he0 rfl)

private theorem c3b_analyticAt_goff_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η ρ₀ : ℝ} {g_off : ℂ → MetricField}
    (hg_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) ρ₀))
    {e : E → ℂ} {x : E → Point} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hx : AnalyticAt ℂ x p₀) (hx0 : x p₀ ∈ Metric.ball (0 : Point) ρ₀) (a b : Index) :
    AnalyticAt ℂ (fun u => g_off (e u) (x u) a b) p₀ :=
  c3b_comp (hg_an a b (0, x p₀) ⟨Metric.mem_ball_self hη, hx0⟩)
    (he.prod hx) (Prod.ext he0 rfl)

private theorem c3b_analyticAt_γ_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η R_hit T_hit : ℝ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    (hγ_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    {e t : E → ℂ} {y k : E → Point} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hy : AnalyticAt ℂ y p₀) (hy0 : ‖y p₀‖ < R_hit)
    (hk : AnalyticAt ℂ k p₀) (hk0 : ‖k p₀‖ < 5)
    (ht : AnalyticAt ℂ t p₀) (ht0 : ‖t p₀‖ < T_hit) :
    AnalyticAt ℂ (fun u => γ_hit (e u) (y u) (k u) (t u)) p₀ :=
  c3b_comp (hγ_an (0, y p₀, k p₀, t p₀) ⟨Metric.mem_ball_self hη, hy0, hk0, ht0⟩)
    (he.prod (hy.prod (hk.prod ht))) (Prod.ext he0 rfl)

private theorem c3b_analyticAt_Atr_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η R_hit T_hit : ℝ} {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (hA_an : ∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    {e t : E → ℂ} {y k : E → Point} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hy : AnalyticAt ℂ y p₀) (hy0 : ‖y p₀‖ < R_hit)
    (hk : AnalyticAt ℂ k p₀) (hk0 : ‖k p₀‖ < 5)
    (ht : AnalyticAt ℂ t p₀) (ht0 : ‖t p₀‖ < T_hit) (l m : Fin 6) :
    AnalyticAt ℂ (fun u => A_tr (e u) (y u) (k u) (t u) l m) p₀ :=
  c3b_comp (hA_an l m (0, y p₀, k p₀, t p₀) ⟨Metric.mem_ball_self hη, hy0, hk0, ht0⟩)
    (he.prod (hy.prod (hk.prod ht))) (Prod.ext he0 rfl)

private theorem c3b_proj_comp {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {p₀ : E} (a : ι) (hf : AnalyticAt ℂ f p₀) :
    AnalyticAt ℂ (fun u => f u a) p₀ :=
  (c3b_proj_an a).comp hf

private theorem c3b_trMu_single (m : Fin 6) :
    trMu (Pi.single m (1 : ℂ)) = if m = 0 ∨ m = 5 then 0 else Pi.single (trUnIdx m) 1 := by
  fin_cases m <;> funext ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [trMu, trIdx, trUnIdx]

private theorem c3b_mulVec_single_one (M : Matrix Index Index ℂ) (a b : Index) :
    M.mulVec (Pi.single a 1) b = M b a := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem c3b_trFrameMat_entry (M : Matrix Index Index ℂ) (l m : Fin 6) :
    trFrameMat M l m =
      if l = 0 then (if m = 0 then 1 else 0)
      else if l = 5 then (if m = 5 then 1 else 0)
      else if m = 0 ∨ m = 5 then 0
      else M (trUnIdx l) (trUnIdx m) := by
  unfold trFrameMat trFrame trVec
  simp only [Matrix.of_apply, c3b_trMu_single]
  by_cases hl0 : l = 0
  · subst hl0; simp [Pi.single_apply, eq_comm]
  · by_cases hl5 : l = 5
    · subst hl5; simp [Pi.single_apply, eq_comm]
    · simp only [hl0, hl5, ↓reduceIte]
      by_cases hm : m = 0 ∨ m = 5
      · simp [hm, Matrix.mulVec_zero]
      · simp [hm, c3b_mulVec_single_one]

private theorem c3b_trFormMatAt_entry (M : Matrix Index Index ℂ) (l m : Fin 6) :
    trFormMatAt M l m =
      (if l = 0 ∧ m = 5 ∨ l = 5 ∧ m = 0 then 1 else 0) +
      (if l = 0 ∨ l = 5 ∨ m = 0 ∨ m = 5 then 0 else M (trUnIdx l) (trUnIdx m)) := by
  unfold trFormMatAt trFormAt metricPair
  simp only [Matrix.of_apply, c3b_trMu_single]
  have h1 : (Pi.single l (1 : ℂ) : Fin 6 → ℂ) 0 * (Pi.single m (1 : ℂ) : Fin 6 → ℂ) 5 +
      (Pi.single l (1 : ℂ) : Fin 6 → ℂ) 5 * (Pi.single m (1 : ℂ) : Fin 6 → ℂ) 0 =
      if l = 0 ∧ m = 5 ∨ l = 5 ∧ m = 0 then 1 else 0 := by
    fin_cases l <;> fin_cases m <;> simp
  rw [h1]; congr 1
  by_cases hl : l = 0 ∨ l = 5
  · have hor : l = 0 ∨ l = 5 ∨ m = 0 ∨ m = 5 := by rcases hl with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    simp [hl, hor, dotProduct]
  · by_cases hm : m = 0 ∨ m = 5
    · simp [hl, hm, Matrix.mulVec_zero, dotProduct]
    · simp [hl, hm, c3b_mulVec_single_one, dotProduct, Pi.single_apply]

private theorem c3b_jt_trFrameMat_congr {N : ℕ} {A B : ℂ → Matrix Index Index ℂ}
    (h : ∀ a b, jetTrunc N (fun ε => A ε a b) = jetTrunc N (fun ε => B ε a b)) (l m : Fin 6) :
    jetTrunc N (fun ε => trFrameMat (A ε) l m) = jetTrunc N (fun ε => trFrameMat (B ε) l m) := by
  simp_rw [c3b_trFrameMat_entry]
  split_ifs <;> first | rfl | exact h _ _

private theorem c3b_comp_congr (compCong : T_6_jet_multivariate_comp_congruent)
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

private theorem c3b_comp_congr_1 (compCong : T_6_jet_multivariate_comp_congruent)
    (N : ℕ) (F : ℂ × ℂ → ℂ) (y z : ℂ → ℂ) (y₀ : ℂ) (hy0 : y 0 = y₀)
    (hy : AnalyticAt ℂ y 0) (hz : AnalyticAt ℂ z 0)
    (hF : AnalyticAt ℂ F (0, y₀))
    (heq : jetTrunc N y = jetTrunc N z) :
    jetTrunc N (fun ε => F (ε, y ε)) = jetTrunc N (fun ε => F (ε, z ε)) := by
  subst hy0
  let F' : ℂ × (Unit → ℂ) → ℂ := fun p => F (p.1, p.2 ())
  have hF' : AnalyticAt ℂ F' (0, fun _ => y 0) :=
    c3b_comp hF (analyticAt_fst.prod (c3b_proj_comp () analyticAt_snd)) rfl
  exact compCong Unit N F' F' (fun ε _ => y ε) (fun ε _ => z ε)
    (AnalyticAt.pi fun _ => hy) (AnalyticAt.pi fun _ => hz) hF' hF'
    (Filter.Eventually.of_forall fun _ => rfl) (funext fun _ => heq)

private theorem c3b_comp_congr_2 (compCong : T_6_jet_multivariate_comp_congruent)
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
    (AnalyticAt.pi fun a => c3b_proj_an (Sum.inl a)).prod
      (AnalyticAt.pi fun b => c3b_proj_an (Sum.inr b))
  have hF' : AnalyticAt ℂ F' (0, Sum.elim (Y₁ 0) (Y₂ 0)) :=
    c3b_comp hF (analyticAt_fst.prod ((hpack _).comp analyticAt_snd)) rfl
  exact compCong (ι₁ ⊕ ι₂) N F' F'
    (fun ε => Sum.elim (Y₁ ε) (Y₂ ε)) (fun ε => Sum.elim (Z₁ ε) (Z₂ ε))
    (AnalyticAt.pi fun s => by cases s; exact hY₁ _; exact hY₂ _)
    (AnalyticAt.pi fun s => by cases s; exact hZ₁ _; exact hZ₂ _)
    hF' hF' (Filter.Eventually.of_forall fun _ => rfl)
    (funext fun s => by cases s; exact heq₁ _; exact heq₂ _)

private theorem c3b_jt_mat_mul_congr (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] (N : ℕ) {A₁ A₂ B₁ B₂ : ℂ → Matrix ι ι ℂ}
    (hA₁ : ∀ a b, AnalyticAt ℂ (fun ε => A₁ ε a b) 0)
    (hA₂ : ∀ a b, AnalyticAt ℂ (fun ε => A₂ ε a b) 0)
    (hB₁ : ∀ a b, AnalyticAt ℂ (fun ε => B₁ ε a b) 0)
    (hB₂ : ∀ a b, AnalyticAt ℂ (fun ε => B₂ ε a b) 0)
    (hA : ∀ a b, jetTrunc N (fun ε => A₁ ε a b) = jetTrunc N (fun ε => A₂ ε a b))
    (hB : ∀ a b, jetTrunc N (fun ε => B₁ ε a b) = jetTrunc N (fun ε => B₂ ε a b))
    (a b : ι) :
    jetTrunc N (fun ε => (A₁ ε * B₁ ε) a b) = jetTrunc N (fun ε => (A₂ ε * B₂ ε) a b) := by
  simp only [Matrix.mul_apply]
  rw [c3b_jt_sum jetCalc N, c3b_jt_sum jetCalc N]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [c3b_jt_mul jetCalc N (hA₁ a k) (hB₁ k b), c3b_jt_mul jetCalc N (hA₂ a k) (hB₂ k b), hA a k, hB k b]
  · intro k _; exact (hA₂ a k).fun_mul (hB₂ k b)
  · intro k _; exact (hA₁ a k).fun_mul (hB₁ k b)

private theorem c3b_jt_mulVec_congr (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] (N : ℕ) {A₁ A₂ : ℂ → Matrix ι ι ℂ} {v₁ v₂ : ℂ → ι → ℂ}
    (hA₁ : ∀ a b, AnalyticAt ℂ (fun ε => A₁ ε a b) 0)
    (hA₂ : ∀ a b, AnalyticAt ℂ (fun ε => A₂ ε a b) 0)
    (hv₁ : ∀ b, AnalyticAt ℂ (fun ε => v₁ ε b) 0)
    (hv₂ : ∀ b, AnalyticAt ℂ (fun ε => v₂ ε b) 0)
    (hA : ∀ a b, jetTrunc N (fun ε => A₁ ε a b) = jetTrunc N (fun ε => A₂ ε a b))
    (hv : ∀ b, jetTrunc N (fun ε => v₁ ε b) = jetTrunc N (fun ε => v₂ ε b))
    (a : ι) :
    jetTrunc N (fun ε => (A₁ ε).mulVec (v₁ ε) a) = jetTrunc N (fun ε => (A₂ ε).mulVec (v₂ ε) a) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [c3b_jt_sum jetCalc N, c3b_jt_sum jetCalc N]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [c3b_jt_mul jetCalc N (hA₁ a k) (hv₁ k), c3b_jt_mul jetCalc N (hA₂ a k) (hv₂ k), hA a k, hv k]
  · intro k _; exact (hA₂ a k).fun_mul (hv₂ k)
  · intro k _; exact (hA₁ a k).fun_mul (hv₁ k)

private theorem c3b_jt_mat_inv_congr (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) {A₁ A₂ : ℂ → Matrix ι ι ℂ}
    (hA₁ : ∀ a b, AnalyticAt ℂ (fun ε => A₁ ε a b) 0)
    (hA₂ : ∀ a b, AnalyticAt ℂ (fun ε => A₂ ε a b) 0)
    (hdet : (A₁ 0).det ≠ 0)
    (hA : ∀ a b, jetTrunc N (fun ε => A₁ ε a b) = jetTrunc N (fun ε => A₂ ε a b)) :
    ∀ a b, jetTrunc N (fun ε => (A₁ ε)⁻¹ a b) = jetTrunc N (fun ε => (A₂ ε)⁻¹ a b) := by
  have hA0 : A₁ 0 = A₂ 0 := by ext a b; exact c3b_jt_eval_zero jetCalc N (hA a b)
  have hdet2 : (A₂ 0).det ≠ 0 := hA0 ▸ hdet
  have hinv1 := AnalyticMatrixInverse.analyticAt_inverse_component A₁ hA₁ hdet
  have hinv2 := AnalyticMatrixInverse.analyticAt_inverse_component A₂ hA₂ hdet2
  intro a b
  have hmul1 : (fun ε => (A₁ ε)⁻¹ a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => ((A₁ ε)⁻¹ * (A₂ ε * (A₂ ε)⁻¹)) a b := by
    filter_upwards [(AnalyticMatrixInverse.analyticAt_det A₂ hA₂).continuousAt.eventually_ne hdet2] with ε hε
    rw [Matrix.mul_nonsing_inv (A₂ ε) (isUnit_iff_ne_zero.2 hε), Matrix.mul_one]
  have hmul2 : (fun ε => (A₂ ε)⁻¹ a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => (((A₁ ε)⁻¹ * A₁ ε) * (A₂ ε)⁻¹) a b := by
    filter_upwards [(AnalyticMatrixInverse.analyticAt_det A₁ hA₁).continuousAt.eventually_ne hdet] with ε hε
    rw [Matrix.nonsing_inv_mul (A₁ ε) (isUnit_iff_ne_zero.2 hε), Matrix.one_mul]
  have hprod_an : ∀ c d, AnalyticAt ℂ (fun ε => ((A₁ ε)⁻¹ * A₂ ε) c d) 0 :=
    c3b_analyticAt_matMul hinv1 hA₂
  have hprod1_an : ∀ c d, AnalyticAt ℂ (fun ε => ((A₁ ε)⁻¹ * A₁ ε) c d) 0 :=
    c3b_analyticAt_matMul hinv1 hA₁
  rw [c3b_jt_congr jetCalc N hmul1, c3b_jt_congr jetCalc N hmul2]
  have hassoc : (fun ε => ((A₁ ε)⁻¹ * (A₂ ε * (A₂ ε)⁻¹)) a b) =
      fun ε => (((A₁ ε)⁻¹ * A₂ ε) * (A₂ ε)⁻¹) a b := funext fun ε => by rw [Matrix.mul_assoc]
  rw [hassoc]
  exact c3b_jt_mat_mul_congr jetCalc N hprod_an hprod1_an hinv2 hinv2
    (fun c d => c3b_jt_mat_mul_congr jetCalc N hinv1 hinv1 hA₂ hA₁ (fun _ _ => rfl) (fun p q => (hA p q).symm) c d)
    (fun _ _ => rfl) a b

private theorem c3b_analyticAt_deriv_vec (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {F : E × ℂ → ι → ℂ} {p₀ : E × ℂ} (hF : AnalyticAt ℂ F p₀) (a : ι) :
    AnalyticAt ℂ (fun p : E × ℂ => deriv (fun t => F (p.1, t)) p.2 a) p₀ := by
  refine (c3b_jt_param_deriv jetCalc ((c3b_proj_an a).comp hF)).congr ?_
  filter_upwards [hF.eventually_analyticAt] with p hp
  exact c3b_deriv_apply (c3b_slice_x hp).differentiableAt a

private theorem c3b_analyticAt_deriv_γ (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {η R_hit T_hit : ℝ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    (hγ_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    {y₀ k₀ : Point} {t₀ : ℂ} (hη : 0 < η) (hy : ‖y₀‖ < R_hit) (hk : ‖k₀‖ < 5) (ht : ‖t₀‖ < T_hit) (a : Index) :
    AnalyticAt ℂ (fun q : (ℂ × Point × Point) × ℂ => deriv (γ_hit q.1.1 q.1.2.1 q.1.2.2) q.2 a)
      ((0, y₀, k₀), t₀) := by
  have hγr : AnalyticAt ℂ (fun q : (ℂ × Point × Point) × ℂ => γ_hit q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((0, y₀, k₀), t₀) :=
    c3b_comp (hγ_an _ ⟨Metric.mem_ball_self hη, hy, hk, ht⟩)
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod
          ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_snd))) rfl
  exact c3b_analyticAt_deriv_vec jetCalc hγr a

private theorem c3b_analyticAt_deriv_γ_comp (jetCalc : T_5_ft14_step_jet_calculus_v1)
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
  c3b_comp (c3b_analyticAt_deriv_γ jetCalc hγ_an hη hy0 hk0 ht0 a)
    ((he.prod (hy.prod hk)).prod ht) (Prod.ext (Prod.ext he0 rfl) rfl)

private theorem c3b_analyticAt_param_fderiv (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] [DecidableEq ι]
    {F : E × (ι → ℂ) → ℂ} {p₀ : E} {x₀ : ι → ℂ}
    (hF : AnalyticAt ℂ F (p₀, x₀)) (b : ι) :
    AnalyticAt ℂ (fun q : E × (ι → ℂ) => fderiv ℂ (fun y => F (q.1, y)) q.2 (Pi.single b 1)) (p₀, x₀) := by
  let G : (E × (ι → ℂ)) × ℂ → ℂ := fun u => F (u.1.1, u.1.2 + u.2 • Pi.single b 1)
  have hG : AnalyticAt ℂ G ((p₀, x₀), 0) :=
    c3b_comp hF ((analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))) (by simp)
  have hderiv := c3b_comp (c3b_jt_param_deriv jetCalc hG) (analyticAt_id.prod analyticAt_const) rfl
  refine hderiv.congr ?_
  filter_upwards [hF.eventually_analyticAt] with q hFq
  have hdiff : DifferentiableAt ℂ (fun y => F (q.1, y)) q.2 := (c3b_slice_x hFq).differentiableAt
  have hline : HasDerivAt (fun t : ℂ => q.2 + t • Pi.single b 1) (Pi.single b 1) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single b (1 : ℂ) : ι → ℂ)).const_add q.2
  have hdiff' : HasFDerivAt (fun y => F (q.1, y)) (fderiv ℂ (fun y => F (q.1, y)) q.2)
      (q.2 + (0 : ℂ) • Pi.single b 1) := by simpa using hdiff.hasFDerivAt
  exact (hdiff'.comp_hasDerivAt (0 : ℂ) hline).deriv

private theorem c3b_analyticAt_p59FderivMatrix (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η ρ₀ : ℝ} {toNormal : ℂ → MPt → MPt}
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    {e : E → ℂ} {x : E → MPt} {p₀ : E}
    (hη : 0 < η) (he : AnalyticAt ℂ e p₀) (he0 : e p₀ = 0)
    (hx : AnalyticAt ℂ x p₀) (hx0 : x p₀ ∈ Metric.ball (0 : MPt) ρ₀) (a b : Index) :
    AnalyticAt ℂ (fun u => p59FderivMatrix (toNormal (e u)) (x u) a b) p₀ := by
  have h1 : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ (fun y => toNormal p.1 y a) p.2 (Pi.single b 1)) (0, x p₀) :=
    c3b_analyticAt_param_fderiv jetCalc ((c3b_proj_an a).comp (htoNormal_an _ ⟨Metric.mem_ball_self hη, hx0⟩)) b
  refine (c3b_comp h1 (he.prod hx) (by simp [he0])).congr ?_
  filter_upwards [(he.continuousAt.prodMk hx.continuousAt).eventually
      (((Metric.isOpen_ball (x := (0 : ℂ)) (ε := η)).prod
        (Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀))).mem_nhds
        ⟨by dsimp only; rw [he0]; exact Metric.mem_ball_self hη, hx0⟩)] with u hu
  exact c3b_fderiv_apply (v := Pi.single b 1) (c3b_slice_x (htoNormal_an _ hu)).differentiableAt a

private theorem c3b_analyticAt_trFrameMat {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {x₀ : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun u => M u a b) x₀) (l m : Fin 6) :
    AnalyticAt ℂ (fun u => trFrameMat (M u) l m) x₀ := by
  simp_rw [c3b_trFrameMat_entry]
  split_ifs <;> first | exact analyticAt_const | exact hM _ _

private theorem c3b_analyticAt_trFormMatAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {x₀ : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun u => M u a b) x₀) (l m : Fin 6) :
    AnalyticAt ℂ (fun u => trFormMatAt (M u) l m) x₀ := by
  simp_rw [c3b_trFormMatAt_entry]
  refine analyticAt_const.fun_add ?_
  split_ifs <;> first | exact analyticAt_const | exact hM _ _

private theorem c3b_scale_cle {d : ℂ} (hd : d ≠ 0) :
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

private theorem c3b_analyticAt_1d_root (compInv : T_6_2_compact_parameter_inverse)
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
    obtain ⟨L, hL⟩ := c3b_scale_cle hd
    refine ⟨L, ?_⟩
    convert (c3b_slice_x hB).differentiableAt.hasDerivAt.hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun u => by simp [hL u, smul_eq_mul, mul_comm]
  obtain ⟨_, V, J, _, hCU, hVo, hHV, _, hJH, hAJ, hJan⟩ :=
    compInv B {(0, t₀)} hC hinj (fun q hq => by rw [mem_singleton_iff.1 hq]; exact hB) hder
  have hV0 : ((0 : ℂ), (0 : ℂ)) ∈ V := by have := hHV ⟨(0, t₀), rfl, rfl⟩; simpa [hB0] using this
  refine ⟨fun ε => J (ε, 0), c3b_slice_eps (hJan _ hV0), ?_, ?_⟩
  · simpa [hB0] using hJH (0, t₀) (hCU rfl)
  · filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (hVo.mem_nhds hV0)] with ε hε
    exact hAJ (ε, 0) hε

private theorem c3b_jt_root_unique (jetCalc : T_5_ft14_step_jet_calculus_v1)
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
    obtain ⟨L, hL⟩ := c3b_scale_cle hd
    refine ⟨L, ?_⟩
    convert (c3b_slice_x hB).differentiableAt.hasDerivAt.hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun u => by simp [hL u, smul_eq_mul, mul_comm]
  obtain ⟨U, V, J, hUo, hCU, _, hHV, _, hJH, _, hJan⟩ :=
    compInv B {(0, t₁ 0)} hC hinj (fun z hz => by rw [mem_singleton_iff.1 hz]; exact hB) hder
  have hmem0 : ((0 : ℂ), t₁ 0) ∈ U := hCU rfl
  have hmem2 : ((0 : ℂ), t₂ 0) ∈ U := by rwa [← h0]
  have hmemV : ((0 : ℂ), B (0, t₁ 0)) ∈ V := hHV ⟨(0, t₁ 0), rfl, rfl⟩
  have hleft1 : t₁ =ᶠ[𝓝 (0 : ℂ)] fun ε => J (ε, B (ε, t₁ ε)) := by
    filter_upwards [(continuousAt_id.prodMk ht₁.continuousAt).eventually (hUo.mem_nhds hmem0)] with ε hε
    exact (hJH (ε, t₁ ε) hε).symm
  have hleft2 : t₂ =ᶠ[𝓝 (0 : ℂ)] fun ε => J (ε, B (ε, t₂ ε)) := by
    filter_upwards [(continuousAt_id.prodMk ht₂.continuousAt).eventually (hUo.mem_nhds hmem2)] with ε hε
    exact (hJH (ε, t₂ ε) hε).symm
  rw [c3b_jt_congr jetCalc N hleft1, c3b_jt_congr jetCalc N hleft2]
  exact c3b_comp_congr_1 compCong N J (fun ε => B (ε, t₁ ε)) (fun ε => B (ε, t₂ ε)) (B (0, t₁ 0)) rfl
    (c3b_slice_curve hB ht₁) (c3b_slice_curve hB ht₂ h0.symm) (hJan _ hmemV) heq

private theorem c3b_deriv_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (a t : ℂ) :
    deriv (fun τ => f (a + τ)) t = deriv f (a + t) := by
  have heq : (fun τ => f (a + τ)) = fun τ => f (τ + a) := funext fun τ => by rw [add_comm]
  rw [heq, deriv_comp_add_const, add_comm]

private theorem c3b_hasDerivAt_pi {ι : Type} [Fintype ι] {φ : ℂ → ι → ℂ} {φ' : ι → ℂ} {x : ℂ} :
    HasDerivAt φ φ' x ↔ ∀ i, HasDerivAt (fun t => φ t i) (φ' i) x :=
  hasFDerivAtFilter_pi'

private theorem c3b_nullDir_hat_ne (i j : K5Chart) (z : P9Pt) (hov : z ∈ k5Overlap i j) :
    nullDir (!i.2, !i.1) (-z 2, -z 4) (p1Hat (!j.2, !j.1).1, p1Hat (!j.2, !j.1).2) ≠ 0 := by
  rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;> simp [nullDir, p1Spinor, p1Hat, k5Overlap] at hov ⊢ <;>
    first | exact hov | exact ⟨hov.2, hov.1⟩

private theorem c3b_nullDir_transition (i j : K5Chart) (z : P9Pt) (hov : z ∈ k5Overlap i j) :
    nullDir (!i.2, !i.1) (-z 2, -z 4) =
      nullDir (!i.2, !i.1) (-z 2, -z 4) (p1Hat (!j.2, !j.1).1, p1Hat (!j.2, !j.1).2) •
        nullDir (!j.2, !j.1) (-(k5Transition i j z) 2, -(k5Transition i j z) 4) := by
  funext a; rcases a with ⟨a1, a2⟩; rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp [nullDir, p1Spinor, p1Hat, k5Transition, k5FlipPi, k5FlipKappa, k5Overlap] at hov ⊢ <;>
    (try rcases hov with ⟨h1, h2⟩) <;> field_simp

private theorem c3b_p59ChartToPhysical_smul_canonDir (c : Bool × Bool) (w : P9Pt) {s : ℂ} (hs : s ≠ 0) :
    p59ChartToPhysical c (hitBase c w) (s • nullDir c (hitDir w)) = w := by
  funext m; rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> fin_cases m <;>
    simp [p59ChartToPhysical, hitBase, nullDir, hitDir, p1Spinor, p1Hat, p1Other, hs]

/-! ### Part 2: Exact tractor algebra, flat geometry & parallel transport along null geodesics -/

private theorem c3b_p1Other_ne_hat (b : Bool) : p1Other b ≠ p1Hat b := by cases b <;> decide

private theorem c3b_hitBase_p59ChartToPhysical (c : Bool × Bool) (y u : MPt)
    (hy : y (p1Hat c.1, p1Hat c.2) = 0) :
    hitBase c (p59ChartToPhysical c y u) = y := by
  funext ⟨a1, a2⟩; rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp [hitBase, p59ChartToPhysical, p1Hat, p1Other] at hy ⊢ <;> try exact hy.symm

private theorem c3b_eq_p1Other_of_ne_hat (b : Bool) {x : Fin 2} (h : x ≠ p1Hat b) : x = p1Other b := by
  cases b <;> fin_cases x <;> simp_all [p1Hat, p1Other]

private theorem c3b_dotProduct_mulVec_adj {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    dotProduct (A.mulVec x) y = dotProduct x (A.transpose.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem c3b_metricPair_pullback_mat {ι : Type*} [Fintype ι]
    (J M : Matrix ι ι ℂ) (u v : ι → ℂ) :
    dotProduct (J.mulVec u) (M.mulVec (J.mulVec v)) =
      dotProduct u ((J.transpose * M * J).mulVec v) := by
  rw [c3b_dotProduct_mulVec_adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem c3b_trFrameMat_one : trFrameMat (1 : Matrix Index Index ℂ) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [trFrameMat, trFrame, trVec, trMu, trIdx, trUnIdx, Matrix.one_mulVec]

private theorem c3b_trFrame_trI (trLin : T_4_2_tractor_linear)
    (F : Matrix Index Index ℂ) (Λ : ℂ) :
    (trFrameMat F).mulVec (trI Λ) = trI Λ := by
  rw [trLin.2.2.1]
  have hmu : trMu (trI Λ) = 0 := by
    funext a; rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp [trMu, trI, trVec, trIdx]
  unfold trFrame
  rw [hmu, Matrix.mulVec_zero]
  funext l; fin_cases l <;> simp [trI, trVec]

private theorem c3b_trFrame_trX (trLin : T_4_2_tractor_linear)
    (F : Matrix Index Index ℂ) :
    (trFrameMat F).mulVec trX = trX := by
  rw [trLin.2.2.1]
  have hmu : trMu trX = 0 := by
    funext a; rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp [trMu, trX, trVec, trIdx]
  unfold trFrame
  rw [hmu, Matrix.mulVec_zero]
  funext l; fin_cases l <;> simp [trX, trVec]

private theorem c3b_trFrame_trTheta (trLin : T_4_2_tractor_linear)
    (F : Matrix Index Index ℂ) (v : Point) :
    (trFrameMat F).mulVec (trTheta v) = trTheta (F.mulVec v) := by
  rw [trLin.2.2.1]
  have hmu : trMu (trTheta v) = v := by
    funext a; rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;>
      simp [trMu, trTheta, trVec, trIdx, trUnIdx]
  unfold trFrame
  rw [hmu]
  funext l; fin_cases l <;> simp [trTheta, trVec]

private theorem c3b_trFrame_inv_mulVec {F : Matrix Index Index ℂ} {u v : Fin 6 → ℂ}
    (hdet : (trFrameMat F).det ≠ 0) (h : (trFrameMat F).mulVec u = v) :
    (trFrameMat F)⁻¹.mulVec v = u := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]

private theorem c3b_trConn_trI (Λ : ℂ) (g : MetricField) (x v : Point) :
    trConn Λ g x v (trI Λ) = 0 := by
  have hmu : trMu (trI Λ) = 0 := by
    funext a; rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp [trMu, trI, trVec, trIdx]
  have hmp : metricPair (g x) v 0 = 0 := by simp [metricPair]
  have hch : christoffelAction g x v 0 = 0 := by funext m; simp [christoffelAction]
  have h0 : (trI Λ) 0 = 1 := by simp [trI, trVec]
  have h5 : (trI Λ) 5 = -Λ / 6 := by simp [trI, trVec]
  unfold trConn
  rw [hmu, hmp, hch, h0, h5]
  have hzero : (Λ / 6) * 1 + -Λ / 6 = 0 := by ring
  rw [hzero, zero_smul, add_zero]
  funext l; fin_cases l <;> simp [trVec]

private theorem c3b_trConn_trTheta_null (Λ : ℂ) (g : MetricField) (x v : Point)
    (hnull : metricPair (g x) v v = 0) :
    trConn Λ g x v (trTheta v) = trTheta (christoffelAction g x v v) := by
  have hmu : trMu (trTheta v) = v := by
    funext a; rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp [trMu, trTheta, trVec, trIdx, trUnIdx]
  have h0 : (trTheta v) 0 = 0 := by simp [trTheta, trVec]
  have h5 : (trTheta v) 5 = 0 := by simp [trTheta, trVec]
  unfold trConn
  rw [hmu, hnull, h0, h5]
  funext l; fin_cases l <;> simp [trTheta, trVec]

private theorem c3b_trConn_trX_sub_t_trTheta (Λ : ℂ) (g : MetricField) (x v : Point) (t : ℂ)
    (hnull : metricPair (g x) v v = 0) :
    trConn Λ g x v (trX - t • trTheta v) =
      trTheta (-t • christoffelAction g x v v + v) := by
  have hmu : trMu (trX - t • trTheta v) = (-t) • v := by
    funext a; rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp [trMu, trX, trTheta, trVec, trIdx, trUnIdx]
  have h0 : (trX - t • trTheta v) 0 = 0 := by simp [trX, trTheta, trVec]
  have h5 : (trX - t • trTheta v) 5 = 1 := by simp [trX, trTheta, trVec]
  have hmp : metricPair (g x) v ((-t) • v) = 0 := by
    unfold metricPair at hnull ⊢; rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hnull, mul_zero]
  have hch : christoffelAction g x v ((-t) • v) = (-t) • christoffelAction g x v v := by
    funext m; simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  unfold trConn
  rw [hmu, hmp, hch, h0, h5]
  funext l; fin_cases l <;> simp [trTheta, trVec]

private theorem c3b_trFormMatAt_det_ne_zero {m : Matrix Index Index ℂ} (hm : m.det ≠ 0) :
    (trFormMatAt m).det ≠ 0 := by
  have hsingle : ∀ (l : Fin 6) (w : Fin 6 → ℂ), (trFormMatAt m).mulVec w l = trFormAt m (Pi.single l 1) w := by
    intro l w
    fin_cases l <;>
      simp [Matrix.mulVec, dotProduct, trFormMatAt, trFormAt, metricPair,
        Fin.sum_univ_six, Fintype.sum_prod_type, Fin.sum_univ_two, trMu, trIdx] <;> ring
  have h0_mu : trMu (Pi.single 0 (1 : ℂ)) = 0 := by
    funext a; rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp [trMu, trIdx]
  have h5_mu : trMu (Pi.single 5 (1 : ℂ)) = 0 := by
    funext a; rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp [trMu, trIdx]
  have hmul : ∀ u : Fin 6 → ℂ, (trFormMatAt m).mulVec (trVec (u 5) (m⁻¹.mulVec (trMu u)) (u 0)) = u := by
    intro u
    have hinv : m.mulVec (m⁻¹.mulVec (trMu u)) = trMu u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]
    have hmu : trMu (trVec (u 5) (m⁻¹.mulVec (trMu u)) (u 0)) = m⁻¹.mulVec (trMu u) := by
      funext a; rcases a with ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;> simp [trMu, trVec, trIdx, trUnIdx]
    funext l
    rw [hsingle]
    fin_cases l
    · simp [trFormAt, trVec, metricPair, h0_mu]
    · have h := congrFun hinv (0, 0)
      simpa [trFormAt, trVec, hmu, metricPair, dotProduct, Matrix.mulVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, trMu, trIdx, trUnIdx] using h
    · have h := congrFun hinv (0, 1)
      simpa [trFormAt, trVec, hmu, metricPair, dotProduct, Matrix.mulVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, trMu, trIdx, trUnIdx] using h
    · have h := congrFun hinv (1, 0)
      simpa [trFormAt, trVec, hmu, metricPair, dotProduct, Matrix.mulVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, trMu, trIdx, trUnIdx] using h
    · have h := congrFun hinv (1, 1)
      simpa [trFormAt, trVec, hmu, metricPair, dotProduct, Matrix.mulVec,
        Fintype.sum_prod_type, Fin.sum_univ_two, trMu, trIdx, trUnIdx] using h
    · simp [trFormAt, trVec, metricPair, h5_mu]
  let invM : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun l l' =>
    trVec ((Pi.single l' (1 : ℂ) : Fin 6 → ℂ) 5) (m⁻¹.mulVec (trMu (Pi.single l' 1))) ((Pi.single l' 1 : Fin 6 → ℂ) 0) l
  have hright : trFormMatAt m * invM = 1 := by
    ext l l'
    have h1 := congrFun (hmul (Pi.single l' 1)) l
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, invM, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  exact (Matrix.isUnit_det_of_right_inverse hright).ne_zero

private theorem c3b_parallel_null_geodesic_identities
    (trPar : T_4_2_tractor_transport_parallel)
    {Λ : ℂ} {g : MetricField} {γ : Point → Point → ℂ → Point}
    {P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ} {ρ₀ R K T : ℝ}
    (hg : ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0)
    (hγ : IsGeodesicFlowOn g R K T γ)
    (hP : IsTractorTransportOn Λ g R K T γ P)
    (hstay : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀)
    (hT : 0 < T)
    {x k : Point} (hx : ‖x‖ < R) (hk : ‖k‖ < K)
    (hnull : ∀ t : ℂ, ‖t‖ < T → metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = 0)
    {u : ℂ} (hu : ‖u‖ < T) :
    (P x k u).det ≠ 0 ∧
    ((P x k u).transpose * trFormMatAt (g (γ x k u)) * P x k u = trFormMatAt (g x)) ∧
    (P x k u).mulVec (trI Λ) = trI Λ ∧
    (P x k u).mulVec (trTheta k) = trTheta (deriv (γ x k) u) ∧
    (P x k u).mulVec (trX + u • trTheta k) = trX := by
  have hpar := trPar Λ g γ P ρ₀ R K T hg hγ hP hstay x k hx hk
  have hform := hpar.1 u hu
  have hdet_P : (P x k u).det ≠ 0 := by
    have hgx := (hg x (by simpa [(hγ.2 x k hx hk).1] using hstay x k 0 hx hk (by simpa using hT))).2.2
    have hdet_H : (trFormMatAt (g x)).det ≠ 0 := c3b_trFormMatAt_det_ne_zero hgx
    intro h0
    have hd := congrArg Matrix.det hform
    simp [Matrix.det_mul, h0] at hd
    exact hdet_H hd.symm
  have hmem_u : u ∈ Metric.ball (0 : ℂ) T := c3b_mem_ball_zero.2 hu
  have hI_eq : (P x k u).mulVec (trI Λ) = trI Λ :=
    hpar.2 (Metric.ball (0 : ℂ) T) (fun _ => trI Λ) Metric.isOpen_ball (convex_ball 0 T)
      (Metric.mem_ball_self hT) (fun t ht => c3b_mem_ball_zero.1 ht)
      (fun t _ => by rw [c3b_trConn_trI, neg_zero]; exact hasDerivAt_const t (trI Λ)) u hmem_u
  have hθ_deriv : ∀ t ∈ Metric.ball (0 : ℂ) T,
      HasDerivAt (fun s => trTheta (deriv (γ x k) s))
        (-trConn Λ g (γ x k t) (deriv (γ x k) t) (trTheta (deriv (γ x k) t))) t := by
    intro t ht
    have htT : ‖t‖ < T := c3b_mem_ball_zero.1 ht
    have hdd := (hγ.2 x k hx hk).2.2 t htT
    rw [c3b_trConn_trTheta_null Λ g _ _ (hnull t htT)]
    have hlin : trTheta (-christoffelAction g (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t)) =
        -trTheta (christoffelAction g (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t)) := by
      funext l; fin_cases l <;> simp [trTheta, trVec]
    rw [← hlin]
    let L_θ : Point →L[ℂ] (Fin 6 → ℂ) := ContinuousLinearMap.pi fun l =>
      match l with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (0, 0)
      | ⟨2, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (0, 1)
      | ⟨3, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (1, 0)
      | ⟨4, _⟩ => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (1, 1)
      | ⟨5, _⟩ => 0
    have hL_eq : ∀ v : Point, L_θ v = trTheta v := fun v => by
      funext l; fin_cases l <;> rfl
    have hcomp : (⇑L_θ ∘ deriv (γ x k)) = fun s => trTheta (deriv (γ x k) s) := funext fun s => hL_eq _
    rw [← hcomp, ← hL_eq]
    exact L_θ.hasFDerivAt.comp_hasDerivAt t hdd
  have hθ_eq : (P x k u).mulVec (trTheta k) = trTheta (deriv (γ x k) u) := by
    have h1 := hpar.2 (Metric.ball (0 : ℂ) T) (fun s => trTheta (deriv (γ x k) s))
      Metric.isOpen_ball (convex_ball 0 T) (Metric.mem_ball_self hT)
      (fun t ht => c3b_mem_ball_zero.1 ht) hθ_deriv u hmem_u
    simpa [(hγ.2 x k hx hk).2.1] using h1
  have hX_eq : (P x k u).mulVec trX = trX - u • trTheta (deriv (γ x k) u) := by
    have hX_deriv : ∀ t ∈ Metric.ball (0 : ℂ) T,
        HasDerivAt (fun s => trX - s • trTheta (deriv (γ x k) s))
          (-trConn Λ g (γ x k t) (deriv (γ x k) t) (trX - t • trTheta (deriv (γ x k) t))) t := by
      intro t ht
      have htT : ‖t‖ < T := c3b_mem_ball_zero.1 ht
      have h1 := (hasDerivAt_const t trX).fun_sub ((hasDerivAt_id t).fun_smul (hθ_deriv t ht))
      refine h1.congr_deriv ?_
      rw [c3b_trConn_trTheta_null Λ g _ _ (hnull t htT), c3b_trConn_trX_sub_t_trTheta Λ g _ _ t (hnull t htT)]
      funext l; fin_cases l <;> simp [trTheta, trVec]
    have h1 := hpar.2 (Metric.ball (0 : ℂ) T) (fun s => trX - s • trTheta (deriv (γ x k) s))
      Metric.isOpen_ball (convex_ball 0 T) (Metric.mem_ball_self hT)
      (fun t ht => c3b_mem_ball_zero.1 ht) hX_deriv u hmem_u
    simpa using h1
  refine ⟨hdet_P, hform, hI_eq, hθ_eq, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hX_eq, hθ_eq, sub_add_cancel]

private theorem c3b_ft2RayBase_eq_hitBase (i : K5Chart) (w : P9Pt) :
    ft2RayBase i w = hitBase (!i.2, !i.1) (generationFlatToPhysical w) := by
  funext u; rcases i with ⟨i1, i2⟩; rcases u with ⟨u1, u2⟩
  cases i1 <;> cases i2 <;> fin_cases u1 <;> fin_cases u2 <;>
    simp [ft2RayBase, ft2Coord, hitBase, generationFlatToPhysical, p1Hat, p1Other]

private theorem c3b_closure_k5Tube_subset {δ_sm δ_big R_sm R_big : ℝ}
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

private theorem c3b_canonChart_isOpen {r : ℝ} {c : Bool × Bool} : IsOpen (canonChart r c) := by
  have hhb : Continuous (hitBase c) := continuous_pi fun a => by
    unfold hitBase; split_ifs
    · exact continuous_const
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
  exact (isOpen_lt hhb.norm continuous_const).inter
    ((isOpen_lt (continuous_apply 3).norm continuous_const).inter
      (isOpen_lt (continuous_apply 4).norm continuous_const))

private theorem c3b_nullDir_null (c : Bool × Bool) (d : ℂ × ℂ) :
    metricPair FixedTangent.metric (nullDir c d) (nullDir c d) = 0 := by
  have hq : metricPair FixedTangent.metric (nullDir c d) (nullDir c d) =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * nullDir c d a * nullDir c d b := by
    simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hq, FixedTangent.quadratic_normalization]
  rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> simp [nullDir, p1Spinor, p1Hat] <;> ring

private theorem c3b_canonDir_null {g : MetricField} {F : Point → Matrix Index Index ℂ} {y : Point}
    {c : Bool × Bool} {w : P9Pt}
    (horth : (F y).transpose * g y * F y = FixedTangent.metric) (hy : hitBase c w = y) :
    metricPair (g y) (canonDir F c w) (canonDir F c w) = 0 := by
  unfold metricPair canonDir
  rw [hy, c3b_metricPair_pullback_mat, horth]
  exact c3b_nullDir_null c (hitDir w)

private theorem c3b_null_vec_eq_smul_nullDir (c : Bool × Bool) (y u : MPt)
    (hnull : metricPair FixedTangent.metric u u = 0)
    (hv : u (p1Hat c.1, p1Hat c.2) ≠ 0) :
    u = u (p1Hat c.1, p1Hat c.2) • nullDir c (hitDir (p59ChartToPhysical c y u)) := by
  have hdet : u (p1Hat c.1, p1Hat c.2) * u (p1Other c.1, p1Other c.2) =
      u (p1Other c.1, p1Hat c.2) * u (p1Hat c.1, p1Other c.2) := by
    have hq : metricPair FixedTangent.metric u u =
        (2 * (if c.1 = c.2 then (1 : ℂ) else -1)) *
          (u (p1Hat c.1, p1Hat c.2) * u (p1Other c.1, p1Other c.2) -
            u (p1Other c.1, p1Hat c.2) * u (p1Hat c.1, p1Other c.2)) := by
      have h1 : metricPair FixedTangent.metric u u =
          ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * u a * u b := by
        simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1, FixedTangent.quadratic_normalization]
      rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simp [p1Hat, p1Other] <;> ring
    rw [hq] at hnull
    have hc : (2 * (if c.1 = c.2 then (1 : ℂ) else -1)) ≠ 0 := by split_ifs <;> norm_num
    exact sub_eq_zero.1 ((mul_eq_zero.1 hnull).resolve_left hc)
  funext ⟨a1, a2⟩
  by_cases h1 : a1 = p1Hat c.1 <;> by_cases h2 : a2 = p1Hat c.2
  · subst h1; subst h2; simp [nullDir, p1Spinor]
  · have ha2 := c3b_eq_p1Other_of_ne_hat c.2 h2; subst h1; subst ha2
    have h4 : p59ChartToPhysical c y u 4 = u (p1Hat c.1, p1Other c.2) / u (p1Hat c.1, p1Hat c.2) := rfl
    simp only [Pi.smul_apply, smul_eq_mul, nullDir, hitDir, h4, p1Spinor,
      ↓reduceIte, c3b_p1Other_ne_hat, one_mul, mul_div_cancel₀ _ hv]
  · have ha1 := c3b_eq_p1Other_of_ne_hat c.1 h1; subst ha1; subst h2
    have h3 : p59ChartToPhysical c y u 3 = u (p1Other c.1, p1Hat c.2) / u (p1Hat c.1, p1Hat c.2) := rfl
    simp only [Pi.smul_apply, smul_eq_mul, nullDir, hitDir, h3, p1Spinor,
      ↓reduceIte, c3b_p1Other_ne_hat, mul_one, mul_div_cancel₀ _ hv]
  · have ha1 := c3b_eq_p1Other_of_ne_hat c.1 h1; have ha2 := c3b_eq_p1Other_of_ne_hat c.2 h2
    subst ha1; subst ha2
    have h3 : p59ChartToPhysical c y u 3 = u (p1Other c.1, p1Hat c.2) / u (p1Hat c.1, p1Hat c.2) := rfl
    have h4 : p59ChartToPhysical c y u 4 = u (p1Hat c.1, p1Other c.2) / u (p1Hat c.1, p1Hat c.2) := rfl
    simp only [Pi.smul_apply, smul_eq_mul, nullDir, hitDir, h3, h4, p1Spinor,
      c3b_p1Other_ne_hat, ↓reduceIte]
    field_simp [hv]; linear_combination hdet

private theorem c3b_analyticAt_hitBase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : Bool × Bool} {w : E → P9Pt} {p₀ : E}
    (hw : ∀ q : Fin 5, AnalyticAt ℂ (fun u => w u q) p₀) (a : Index) :
    AnalyticAt ℂ (fun u => hitBase c (w u) a) p₀ := by
  unfold hitBase
  split_ifs
  · exact analyticAt_const
  · exact hw 0
  · exact hw 1
  · exact hw 2

private theorem c3b_analyticAt_nullDir {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem c3b_analyticAt_canonDir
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
    AnalyticAt.pi (c3b_analyticAt_hitBase hw)
  have hF : ∀ a' b' : Index, AnalyticAt ℂ (fun u => F_hit (e u) (hitBase c (w u)) a' b') p₀ :=
    c3b_analyticAt_Fhit_comp hF_an hη he he0 hy_pi hy0
  exact c3b_analyticAt_mulVec hF (c3b_analyticAt_nullDir hw) a

/-! ### Part 3: Single-chart tractor bundle identification (split into 3 focused lemmas) -/

private theorem c3b_single_chart_pointwise
    (c2 : T_5_9_isometry_geodesic_tractor_v1)
    (trFrameMatThm : T_4_2_tractor_frame_matrix)
    (trLin : T_4_2_tractor_linear)
    (trPar : T_4_2_tractor_transport_parallel)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt} {affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hR2 : R_big < 2)
    (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hg_off_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) ρ₀))
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hA_tr_an : ∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsMarkedRadialNormalOn (g_off ε) ρ₀ ∧
      (∀ x ∈ Metric.ball (0 : MPt) ρ₀, ∀ a b : Index,
        ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b = R.lift.rawMetric ε x a b) ∧
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε))
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hw_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => chartToPhysical ε i z q) 0)
    (hw0 : chartToPhysical 0 i z = generationFlatToPhysical z)
    (horig_an : AnalyticAt ℂ (fun ε => affineOrigin ε i z) 0) (horig0 : affineOrigin 0 i z = 0) :
    let c := P.physicalChart i
    let y_st : ℂ → MPt := fun ε => hitBase c (chartToPhysical ε i z)
    let k_st : ℂ → MPt := fun ε => canonDir (F_hit ε) c (chartToPhysical ε i z)
    let x0 : ℂ → MPt := fun ε => R.lift.rayPoint ε i z 0
    let M_F : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (F_hit ε (y_st ε))
    let P_0 : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z)
    let M_J : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (p59FderivMatrix (toNormal ε) (x0 ε))
    let B : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => (M_F ε)⁻¹ * (P_0 ε)⁻¹ * M_J ε
    (B 0).det ≠ 0 ∧
    (∀ l m, AnalyticAt ℂ (fun ε => (M_F ε)⁻¹ l m) 0) ∧
    (∀ l m, AnalyticAt ℂ (fun ε => (P_0 ε)⁻¹ l m) 0) ∧
    (∀ l m, AnalyticAt ℂ (fun ε => M_J ε l m) 0) ∧
    (∀ l m, AnalyticAt ℂ (fun ε => B ε l m) 0) ∧
    ∀ᶠ ε in 𝓝 (0 : ℂ),
      ((M_F ε)⁻¹.transpose * trFormMatAt FixedTangent.metric * (M_F ε)⁻¹ = trFormMatAt (g_off ε (y_st ε))) ∧
      ((P_0 ε)⁻¹.transpose * trFormMatAt (g_off ε (y_st ε)) * (P_0 ε)⁻¹ =
        trFormMatAt (g_off ε (γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z)))) ∧
      ((M_J ε).transpose * trFormMatAt (g_off ε (toNormal ε (x0 ε))) * M_J ε =
        trFormMatAt (R.lift.rawMetric ε (x0 ε))) ∧
      ((B ε).mulVec (trI (ε * Λ)) = trI (ε * Λ)) ∧
      ((B ε).mulVec trX = trX + affineOrigin ε i z • tractorT P.physicalChart i (chartToPhysical ε i z)) ∧
      ((M_F ε)⁻¹.mulVec ((P_0 ε)⁻¹.mulVec (trTheta (deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z)))) =
        tractorT P.physicalChart i (chartToPhysical ε i z)) := by
  intro c y_st k_st x0 M_F P_0 M_J B
  have hz_tube : z ∈ k5Tube δ_sm R_sm := hChart i hz
  have hB_big := hBig i z (c3b_closure_k5Tube_subset hδlt hRlt (subset_closure hz_tube))
  have hbase_mem : ft2RayBase i z ∈ Metric.ball (0 : MPt) R_hit := c3b_mem_ball_zero.2 hB_big.2.2
  have hbase_ρ₀ : ft2RayBase i z ∈ Metric.ball (0 : MPt) ρ₀ := Metric.ball_subset_ball hRρ.le hbase_mem
  have hT_pos : 0 < T_hit := hρray.trans hρT
  have hy0 : y_st 0 = ft2RayBase i z := by simp [y_st, hw0, c, hP.2.2.2.1 i, ← c3b_ft2RayBase_eq_hitBase]
  have hy0_lt : ‖y_st 0‖ < R_hit := by rw [hy0]; exact hB_big.2.2
  have hy0_mem : y_st 0 ∈ Metric.ball (0 : MPt) R_hit := c3b_mem_ball_zero.2 hy0_lt
  have hx00 : x0 0 = ft2RayBase i z := hB_big.2.1
  have hx00_ρ₀ : x0 0 ∈ Metric.ball (0 : MPt) ρ₀ := by rw [hx00]; exact hbase_ρ₀
  have htn0 : toNormal 0 (x0 0) = ft2RayBase i z := by rw [hx00]; exact (hg_off_0 _ hbase_ρ₀).2
  have htn0_ρ₀ : toNormal 0 (x0 0) ∈ Metric.ball (0 : MPt) ρ₀ := by rw [htn0]; exact hbase_ρ₀
  have horig0_mem : affineOrigin 0 i z ∈ Metric.ball (0 : ℂ) T_hit := by rw [horig0]; exact Metric.mem_ball_self hT_pos
  have hy_an := c3b_analyticAt_hitBase (c := c) hw_an
  have hk_an := c3b_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hw_an hy0_lt
  have hk0_lt : ‖k_st 0‖ < 5 := by
    have hk0 : k_st 0 = (F_hit 0 (ft2RayBase i z)).mulVec (nullDir c (-z 2, -z 4)) := by
      dsimp only [k_st, canonDir]
      rw [show hitBase c (chartToPhysical 0 i z) = ft2RayBase i z from hy0, hw0]; rfl
    rw [hk0]
    exact (hHitFlow 0 (Metric.mem_ball_self hη)).2.2.1.2.2.2.2.2.2.2.1 c (ft2RayBase i z) (-z 2, -z 4) hB_big.2.2
      (by simpa using hz_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hz_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hx0_an : ∀ a, AnalyticAt ℂ (fun ε => x0 ε a) 0 := fun a =>
    c3b_comp (hB_big.1 a) (analyticAt_id.prod (analyticAt_const.prod analyticAt_const)) rfl
  have hJ0_eq : p59FderivMatrix (toNormal 0) (x0 0) = 1 := by
    ext a b
    have hev : toNormal 0 =ᶠ[𝓝 (x0 0)] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx00_ρ₀) fun u hu => (hg_off_0 u hu).2
    have hd : fderiv ℂ (toNormal 0) (x0 0) = ContinuousLinearMap.id ℂ MPt :=
      ((hasFDerivAt_id (x0 0)).congr_of_eventuallyEq hev).fderiv
    simp [p59FderivMatrix, hd, Pi.single_apply, Matrix.one_apply]
  have hMF0 : M_F 0 = 1 := by simp [M_F, hy0, hF_hit_0 _ hbase_mem, c3b_trFrameMat_one]
  have hP00 : P_0 0 = 1 := by
    have htr0 := (hHitFlow 0 (Metric.mem_ball_self hη)).2.2.2
    dsimp only [P_0]; rw [horig0]; exact (htr0.2 (y_st 0) (k_st 0) hy0_lt hk0_lt).1
  have hMJ0 : M_J 0 = 1 := by simp [M_J, hJ0_eq, c3b_trFrameMat_one]
  have hB0_det : (B 0).det ≠ 0 := by
    have hB0 : B 0 = 1 := by change (M_F 0)⁻¹ * (P_0 0)⁻¹ * M_J 0 = 1; simp [hMF0, hP00, hMJ0]
    rw [hB0, Matrix.det_one]; exact one_ne_zero
  have hy_pi : AnalyticAt ℂ y_st 0 := AnalyticAt.pi hy_an
  have hk_pi : AnalyticAt ℂ k_st 0 := AnalyticAt.pi hk_an
  have hx0_pi : AnalyticAt ℂ x0 0 := AnalyticAt.pi hx0_an
  have hMF_an := c3b_analyticAt_trFrameMat (c3b_analyticAt_Fhit_comp hF_hit_an hη analyticAt_id rfl hy_pi hy0_lt)
  have hP0_an : ∀ l m, AnalyticAt ℂ (fun ε => P_0 ε l m) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hy_pi hy0_lt hk_pi hk0_lt horig_an (by simpa [horig0] using hT_pos)
  have hJ_an : ∀ a b, AnalyticAt ℂ (fun ε => p59FderivMatrix (toNormal ε) (x0 ε) a b) 0 :=
    c3b_analyticAt_p59FderivMatrix jetCalc htoNormal_an hη analyticAt_id rfl hx0_pi hx00_ρ₀
  have hMJ_an := c3b_analyticAt_trFrameMat hJ_an
  have hMFinv_an := AnalyticMatrixInverse.analyticAt_inverse_component M_F hMF_an (by rw [hMF0, Matrix.det_one]; exact one_ne_zero)
  have hP0inv_an := AnalyticMatrixInverse.analyticAt_inverse_component P_0 hP0_an (by rw [hP00, Matrix.det_one]; exact one_ne_zero)
  have hB_an : ∀ l m, AnalyticAt ℂ (fun ε => B ε l m) 0 :=
    c3b_analyticAt_matMul (c3b_analyticAt_matMul hMFinv_an hP0inv_an) hMJ_an
  refine ⟨hB0_det, hMFinv_an, hP0inv_an, hMJ_an, hB_an, ?_⟩
  have hcont_tn : ContinuousAt (fun ε => toNormal ε (x0 ε)) 0 :=
    (c3b_slice_curve (htoNormal_an _ ⟨Metric.mem_ball_self hη, hbase_ρ₀⟩) (AnalyticAt.pi hx0_an) hx00).continuousAt
  have hcont_raw : ContinuousAt (fun ε => (R.lift.rawMetric ε (x0 ε)).det) 0 := by
    have htn_pi : AnalyticAt ℂ (fun ε => toNormal ε (x0 ε)) 0 :=
      c3b_analyticAt_toNormal_comp htoNormal_an hη analyticAt_id rfl hx0_pi hx00_ρ₀
    have hg_tn_an : ∀ q p, AnalyticAt ℂ (fun ε => g_off ε (toNormal ε (x0 ε)) q p) 0 :=
      c3b_analyticAt_goff_comp hg_off_an hη analyticAt_id rfl htn_pi (by rw [htn0]; exact hbase_ρ₀)
    have hpb_an : ∀ a b, AnalyticAt ℂ (fun ε =>
        ((p59FderivMatrix (toNormal ε) (x0 ε)).transpose * g_off ε (toNormal ε (x0 ε)) *
          p59FderivMatrix (toNormal ε) (x0 ε)) a b) 0 :=
      c3b_analyticAt_matMul (c3b_analyticAt_matMul (fun p q => hJ_an q p) hg_tn_an) hJ_an
    have hraw_an : ∀ a b, AnalyticAt ℂ (fun ε => R.lift.rawMetric ε (x0 ε) a b) 0 := fun a b => by
      have h1 : AnalyticAt ℂ (fun ε => ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) (x0 ε) a b) 0 :=
        (hpb_an a b).congr (Filter.Eventually.of_forall fun ε => rfl)
      refine h1.congr ?_
      filter_upwards [Metric.ball_mem_nhds 0 hη,
        (AnalyticAt.pi hx0_an).continuousAt.eventually ((Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀)).mem_nhds hx00_ρ₀)] with ε hε hxε
      exact (hHitFlow ε hε).2.1 _ hxε a b
    exact (AnalyticMatrixInverse.analyticAt_det _ hraw_an).continuousAt
  have hraw0_det : (R.lift.rawMetric 0 (x0 0)).det ≠ 0 := by
    have h1 : R.lift.rawMetric 0 (x0 0) = FixedTangent.metric := by
      ext a b
      rw [← (hHitFlow 0 (Metric.mem_ball_self hη)).2.1 (x0 0) hx00_ρ₀ a b]
      have hJ1 : ActualNonlinearMetricPullback.jacobian (toNormal 0) (x0 0) = 1 := hJ0_eq
      simp [ActualNonlinearMetricPullback.pullback, hJ1, htn0, (hg_off_0 _ hbase_ρ₀).1]
    rw [h1]; exact (FixedTangent.metricOver_isUnit_det ℂ).ne_zero
  filter_upwards [Metric.ball_mem_nhds 0 hη,
    (AnalyticAt.pi hy_an).continuousAt.eventually ((Metric.isOpen_ball (x := (0 : MPt)) (ε := R_hit)).mem_nhds hy0_mem),
    (AnalyticAt.pi hk_an).continuousAt.eventually ((Metric.isOpen_ball (x := (0 : MPt)) (ε := 5)).mem_nhds (c3b_mem_ball_zero.2 hk0_lt)),
    horig_an.continuousAt.eventually ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := T_hit)).mem_nhds horig0_mem),
    (AnalyticAt.pi hx0_an).continuousAt.eventually ((Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀)).mem_nhds hx00_ρ₀),
    hcont_tn.eventually ((Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀)).mem_nhds htn0_ρ₀),
    hcont_raw.eventually_ne hraw0_det] with ε hε hyε hkε hoε hxε htnε hrawdet
  have hfl := (hHitFlow ε hε).2.2.1
  have htr := (hHitFlow ε hε).2.2.2
  have horth := (hfl.2.2.2.2.2.1.2 (y_st ε) hyε).2.1
  have hFm := trFrameMatThm (g_off ε (y_st ε)) (F_hit ε (y_st ε)) horth
  have hdetF : (M_F ε).det ≠ 0 := hFm.2
  have hFform : (M_F ε)⁻¹.transpose * trFormMatAt FixedTangent.metric * (M_F ε)⁻¹ = trFormMatAt (g_off ε (y_st ε)) := by
    have hmulT : (M_F ε)⁻¹.transpose * (M_F ε).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetF), Matrix.transpose_one]
    calc (M_F ε)⁻¹.transpose * trFormMatAt FixedTangent.metric * (M_F ε)⁻¹
        = ((M_F ε)⁻¹.transpose * (M_F ε).transpose) * trFormMatAt (g_off ε (y_st ε)) * (M_F ε * (M_F ε)⁻¹) := by
          dsimp only [M_F]; rw [← hFm.1]; simp only [Matrix.mul_assoc]
      _ = trFormMatAt (g_off ε (y_st ε)) := by rw [hmulT, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetF), Matrix.one_mul, Matrix.mul_one]
  have hnull_γ : ∀ t : ℂ, ‖t‖ < T_hit → metricPair (g_off ε (γ_hit ε (y_st ε) (k_st ε) t))
      (deriv (γ_hit ε (y_st ε) (k_st ε)) t) (deriv (γ_hit ε (y_st ε) (k_st ε)) t) = 0 := fun t ht =>
    (hfl.2.2.2.2.2.2.2.2.2.2.2.1 (y_st ε) (k_st ε) t (c3b_mem_ball_zero.1 hyε) (c3b_mem_ball_zero.1 hkε) ht).2.trans
      (c3b_canonDir_null horth rfl)
  have hyε' : ‖y_st ε‖ < R_hit := c3b_mem_ball_zero.1 hyε
  have hkε' : ‖k_st ε‖ < 5 := c3b_mem_ball_zero.1 hkε
  have hoε' : ‖affineOrigin ε i z‖ < T_hit := c3b_mem_ball_zero.1 hoε
  have hpar := c3b_parallel_null_geodesic_identities trPar hfl.2.2.2.2.1 hfl.2.2.2.2.2.2.1 htr
    hfl.2.2.2.2.2.2.2.2.1 hT_pos hyε' hkε' hnull_γ hoε'
  have hdetP : (P_0 ε).det ≠ 0 := hpar.1
  have hPform : (P_0 ε)⁻¹.transpose * trFormMatAt (g_off ε (y_st ε)) * (P_0 ε)⁻¹ =
      trFormMatAt (g_off ε (γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z))) := by
    have hmulT : (P_0 ε)⁻¹.transpose * (P_0 ε).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetP), Matrix.transpose_one]
    calc (P_0 ε)⁻¹.transpose * trFormMatAt (g_off ε (y_st ε)) * (P_0 ε)⁻¹
        = ((P_0 ε)⁻¹.transpose * (P_0 ε).transpose) * trFormMatAt (g_off ε (γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z))) *
            (P_0 ε * (P_0 ε)⁻¹) := by dsimp only [P_0]; rw [← hpar.2.1]; simp only [Matrix.mul_assoc]
      _ = trFormMatAt (g_off ε (γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z))) := by
          rw [hmulT, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetP), Matrix.one_mul, Matrix.mul_one]
  have hJform : (M_J ε).transpose * trFormMatAt (g_off ε (toNormal ε (x0 ε))) * M_J ε = trFormMatAt (R.lift.rawMetric ε (x0 ε)) :=
    (c2.1 (ε * Λ) (g_off ε) (R.lift.rawMetric ε) (toNormal ε) (fun _ => x0 ε) 0
      (c3b_slice_x (htoNormal_an _ ⟨hε, hxε⟩)) (fun p q => c3b_slice_x (hg_off_an p q _ ⟨hε, htnε⟩))
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds htnε) fun y hy p q => (hfl.2.2.2.2.1 y (c3b_mem_ball_zero.1 hy)).2.1 p q)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxε) fun y hy a b => ((hHitFlow ε hε).2.1 y hy a b).symm)
      hrawdet analyticAt_const).2.2.1
  have hI_act : (B ε).mulVec (trI (ε * Λ)) = trI (ε * Λ) := by
    dsimp only [B]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, c3b_trFrame_trI trLin]
    have h1 : (P_0 ε)⁻¹.mulVec (trI (ε * Λ)) = trI (ε * Λ) := by
      dsimp only [P_0]
      conv_lhs => rw [← hpar.2.2.1]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetP), Matrix.one_mulVec]
    rw [h1]; exact c3b_trFrame_inv_mulVec hdetF (c3b_trFrame_trI trLin _ _)
  have hθ_act : (M_F ε)⁻¹.mulVec ((P_0 ε)⁻¹.mulVec (trTheta (deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z)))) =
      tractorT P.physicalChart i (chartToPhysical ε i z) := by
    have h1 : (P_0 ε)⁻¹.mulVec (trTheta (deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z))) = trTheta (k_st ε) := by
      dsimp only [P_0]
      rw [← hpar.2.2.2.1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetP), Matrix.one_mulVec]
    rw [h1]; exact c3b_trFrame_inv_mulVec hdetF (c3b_trFrame_trTheta trLin _ _)
  have hX_act : (B ε).mulVec trX = trX + affineOrigin ε i z • tractorT P.physicalChart i (chartToPhysical ε i z) := by
    dsimp only [B]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, c3b_trFrame_trX trLin]
    have h1 : (P_0 ε)⁻¹.mulVec trX = trX + affineOrigin ε i z • trTheta (k_st ε) := by
      dsimp only [P_0]
      conv_lhs => rw [← hpar.2.2.2.2]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetP), Matrix.one_mulVec]
    have hMF_k : (M_F ε)⁻¹.mulVec (trTheta (k_st ε)) = tractorT P.physicalChart i (chartToPhysical ε i z) :=
      c3b_trFrame_inv_mulVec hdetF (c3b_trFrame_trTheta trLin _ _)
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, c3b_trFrame_inv_mulVec hdetF (c3b_trFrame_trX trLin _), hMF_k]
  exact ⟨hFform, hPform, hJform, hI_act, hX_act, hθ_act⟩

private theorem c3b_single_chart_H_clause
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt} {affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hSel : IsStrictSourceSelectedTractorV2 Λ C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hT_pos : 0 < T_hit)
    (hg_off_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) ρ₀))
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hγ0 : ∀ (y k : Point), ‖y‖ < R_hit → ‖k‖ < 5 → γ_hit 0 y k 0 = y)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hx0_an : ∀ a, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z 0 a) 0)
    (hx00 : R.lift.rayPoint 0 i z 0 = ft2RayBase i z)
    (hbase_lt : ‖ft2RayBase i z‖ < R_hit)
    (hy_an : ∀ a, AnalyticAt ℂ (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hy0 : hitBase (P.physicalChart i) (chartToPhysical 0 i z) = ft2RayBase i z)
    (hk_an : ∀ a, AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hk0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (chartToPhysical 0 i z)‖ < 5)
    (horig_an : AnalyticAt ℂ (fun ε => affineOrigin ε i z) 0)
    (horig0 : affineOrigin 0 i z = 0)
    (hMJ_an : ∀ l m, AnalyticAt ℂ (fun ε => trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z 0)) l m) 0)
    (htn_eq_γorig : ∀ a : Index, jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z 0) a) =
      jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
        (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (affineOrigin ε i z) a))
    (hpt_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      let y_st := hitBase (P.physicalChart i) (chartToPhysical ε i z)
      let k_st := canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)
      let M_F := trFrameMat (F_hit ε y_st)
      let P_0 := A_tr ε y_st k_st (affineOrigin ε i z)
      let M_J := trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z 0))
      (M_F⁻¹.transpose * trFormMatAt FixedTangent.metric * M_F⁻¹ = trFormMatAt (g_off ε y_st)) ∧
      (P_0⁻¹.transpose * trFormMatAt (g_off ε y_st) * P_0⁻¹ =
        trFormMatAt (g_off ε (γ_hit ε y_st k_st (affineOrigin ε i z)))) ∧
      (M_J.transpose * trFormMatAt (g_off ε (toNormal ε (R.lift.rayPoint ε i z 0))) * M_J =
        trFormMatAt (R.lift.rawMetric ε (R.lift.rayPoint ε i z 0)))) :
    let B : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε =>
      (trFrameMat (F_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))))⁻¹ *
        (A_tr ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
          (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))
          (affineOrigin ε i z))⁻¹ *
        trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z 0))
    ∀ q r : Fin 6,
      jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, H, _, _, _) => H i z q r) =
      jetTrunc N (fun ε => ((B ε).transpose * trFormMatAt FixedTangent.metric * B ε) q r) := by
  intro B q r
  let c := P.physicalChart i
  let y_st : ℂ → MPt := fun ε => hitBase c (chartToPhysical ε i z)
  let k_st : ℂ → MPt := fun ε => canonDir (F_hit ε) c (chartToPhysical ε i z)
  let x0 : ℂ → MPt := fun ε => R.lift.rayPoint ε i z 0
  let M_J : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (p59FderivMatrix (toNormal ε) (x0 ε))
  have hbase_ρ₀ : ft2RayBase i z ∈ Metric.ball (0 : MPt) ρ₀ :=
    Metric.ball_subset_ball hRρ.le (c3b_mem_ball_zero.2 hbase_lt)
  have hy0_lt : ‖y_st 0‖ < R_hit := by dsimp only [y_st]; rw [hy0]; exact hbase_lt
  have htn0 : toNormal 0 (x0 0) = ft2RayBase i z := by dsimp only [x0]; rw [hx00]; exact (hg_off_0 _ hbase_ρ₀).2
  have hγo0 : γ_hit 0 (y_st 0) (k_st 0) (affineOrigin 0 i z) = ft2RayBase i z := by
    rw [horig0, hγ0 (y_st 0) (k_st 0) hy0_lt hk0_lt]; dsimp only [y_st]; exact hy0
  rw [(hSel.1.2 i z hz).2.2.2.2.2.2.1 q r]
  have hL_ev : (fun ε => trFormMatAt (R.lift.rawMetric ε (x0 ε)) q r) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ((M_J ε).transpose * trFormMatAt (g_off ε (toNormal ε (x0 ε))) * M_J ε) q r :=
    hpt_ev.mono fun ε hε => (congrFun (congrFun hε.2.2 q) r).symm
  have hR_ev : (fun ε => ((B ε).transpose * trFormMatAt FixedTangent.metric * B ε) q r) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ((M_J ε).transpose * trFormMatAt (g_off ε (γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z))) * M_J ε) q r :=
    hpt_ev.mono fun ε hε => by
      have h1 : (B ε).transpose * trFormMatAt FixedTangent.metric * B ε =
          (M_J ε).transpose * trFormMatAt (g_off ε (γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z))) * M_J ε := by
        change ((trFrameMat (F_hit ε (y_st ε)))⁻¹ * (A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z))⁻¹ * M_J ε).transpose *
          trFormMatAt FixedTangent.metric * ((trFrameMat (F_hit ε (y_st ε)))⁻¹ * (A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z))⁻¹ * M_J ε) = _
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        have ha : (trFrameMat (F_hit ε (y_st ε)))⁻¹.transpose * (trFormMatAt FixedTangent.metric *
            ((trFrameMat (F_hit ε (y_st ε)))⁻¹ * ((A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z))⁻¹ * M_J ε))) =
            ((trFrameMat (F_hit ε (y_st ε)))⁻¹.transpose * trFormMatAt FixedTangent.metric * (trFrameMat (F_hit ε (y_st ε)))⁻¹) *
              ((A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z))⁻¹ * M_J ε) := by simp only [Matrix.mul_assoc]
        rw [ha, hε.1]
        have hb : (A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z))⁻¹.transpose * (trFormMatAt (g_off ε (y_st ε)) *
            ((A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z))⁻¹ * M_J ε)) =
            ((A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z))⁻¹.transpose * trFormMatAt (g_off ε (y_st ε)) *
              (A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z))⁻¹) * M_J ε := by simp only [Matrix.mul_assoc]
        rw [hb, hε.2.1]
      exact congrFun (congrFun h1 q) r
  rw [c3b_jt_congr jetCalc N hL_ev, c3b_jt_congr jetCalc N hR_ev]
  have htn_pi : AnalyticAt ℂ (fun ε => toNormal ε (x0 ε)) 0 :=
    c3b_analyticAt_toNormal_comp htoNormal_an hη analyticAt_id rfl (AnalyticAt.pi hx0_an) (by dsimp only [x0]; rw [hx00]; exact hbase_ρ₀)
  have hγo_pi : AnalyticAt ℂ (fun ε => γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z)) 0 :=
    c3b_analyticAt_γ_comp hγ_hit_an hη analyticAt_id rfl (AnalyticAt.pi hy_an) hy0_lt
      (AnalyticAt.pi hk_an) hk0_lt horig_an (by simpa [horig0] using hT_pos)
  have htn_an : ∀ a, AnalyticAt ℂ (fun ε => toNormal ε (x0 ε) a) 0 := fun a => c3b_proj_comp a htn_pi
  have hγo_an : ∀ a, AnalyticAt ℂ (fun ε => γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z) a) 0 := fun a => c3b_proj_comp a hγo_pi
  have hH1_an := c3b_analyticAt_trFormMatAt (c3b_analyticAt_goff_comp hg_off_an hη analyticAt_id rfl htn_pi (by rw [htn0]; exact hbase_ρ₀))
  have hH2_an := c3b_analyticAt_trFormMatAt (c3b_analyticAt_goff_comp hg_off_an hη analyticAt_id rfl hγo_pi (by rw [hγo0]; exact hbase_ρ₀))
  have hH_mat_eq : ∀ l m, jetTrunc N (fun ε => trFormMatAt (g_off ε (toNormal ε (x0 ε))) l m) =
      jetTrunc N (fun ε => trFormMatAt (g_off ε (γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z))) l m) := fun l m =>
    c3b_comp_congr compCong N (fun p : ℂ × Point => trFormMatAt (g_off p.1 p.2) l m)
      (fun ε => toNormal ε (x0 ε)) (fun ε => γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z)) (ft2RayBase i z) htn0
      htn_an hγo_an
      (c3b_analyticAt_trFormMatAt (M := fun p : ℂ × Point => g_off p.1 p.2)
        (fun a b => hg_off_an a b (0, ft2RayBase i z) ⟨Metric.mem_ball_self hη, hbase_ρ₀⟩) l m)
      htn_eq_γorig
  exact c3b_jt_mat_mul_congr jetCalc N
    (c3b_analyticAt_matMul (fun a b => hMJ_an b a) hH1_an)
    (c3b_analyticAt_matMul (fun a b => hMJ_an b a) hH2_an)
    hMJ_an hMJ_an
    (fun a b => c3b_jt_mat_mul_congr jetCalc N (fun p q => hMJ_an q p) (fun p q => hMJ_an q p) hH1_an hH2_an (fun _ _ => rfl) hH_mat_eq a b)
    (fun _ _ => rfl) q r

private theorem c3b_single_chart_T_vec
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit ρ_ray : ℝ}
    {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hAn : IsAnalyticSourceReadout C R) (hSel : IsStrictSourceSelectedTractorV2 Λ C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hdom : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hx00 : R.lift.rayPoint 0 i z 0 = ft2RayBase i z)
    (hbase_lt : ‖ft2RayBase i z‖ < R_hit)
    (hy_an : ∀ a, AnalyticAt ℂ (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hy0_lt : ‖hitBase (P.physicalChart i) (chartToPhysical 0 i z)‖ < R_hit)
    (hk_an : ∀ a, AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hk0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (chartToPhysical 0 i z)‖ < 5)
    (hslope_an : AnalyticAt ℂ (fun ε => affineSlope ε i z) 0)
    (horig_an : AnalyticAt ℂ (fun ε => affineOrigin ε i z) 0) (horig0 : affineOrigin 0 i z = 0)
    (hs0_eq_orig : jetTrunc N (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z 0) =
      jetTrunc N (fun ε => affineOrigin ε i z))
    (hgeo0_an : AnalyticAt ℂ (fun v : ℂ × ℂ => p59PhysicalAffineParam R affineSlope physicalHitTime v.1 i z v.2) (0, 0))
    (hgeo0_vel : ∀ a : Index,
      jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) 0 a) =
        jetTrunc N (fun ε => deriv (p59PhysicalAffineParam R affineSlope physicalHitTime ε i z) 0 *
          deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
            (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)))
            (p59PhysicalAffineParam R affineSlope physicalHitTime ε i z 0) a)) :
    ∀ a : Index,
      jetTrunc N (fun ε => R.lift.density ε (R.lift.rayPoint ε i z 0) ^ 2 *
          deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) 0 a) =
      jetTrunc N (fun ε => affineSlope ε i z *
          deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
            (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)))
            (affineOrigin ε i z) a) := by
  let c := P.physicalChart i
  let y_st : ℂ → MPt := fun ε => hitBase c (chartToPhysical ε i z)
  let k_st : ℂ → MPt := fun ε => canonDir (F_hit ε) c (chartToPhysical ε i z)
  let x0 : ℂ → MPt := fun ε => R.lift.rayPoint ε i z 0
  have hT_pos : 0 < T_hit := hρray.trans hρT
  have hbase_ρ₀ : ft2RayBase i z ∈ Metric.ball (0 : MPt) ρ₀ :=
    Metric.ball_subset_ball hRρ.le (c3b_mem_ball_zero.2 hbase_lt)
  have htr_z := hSel.1.1 i z hz
  have h0d := htr_z.2.2.2.2.2.2.2.2.2 0 htr_z.2.2.1
  have hoff_an : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceReadoutAffineOffset R p.1 i z p.2) (0, 0) :=
    (h0d.2.1 0 1).fun_div ((c3b_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul h0d.1) (mul_ne_zero h0d.2.2.1 h0d.2.2.1)
  have hdens_an := c3b_slice_eps h0d.1
  have hdens_sq_an : AnalyticAt ℂ (fun ε => R.lift.density ε (x0 ε) ^ 2) 0 :=
    (hdens_an.fun_mul hdens_an).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
  have hray_an := AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hz) 0 (hdom i z hz (Metric.mem_ball_self hρray))).1
  have htn_an : AnalyticAt ℂ (fun p : ℂ × ℂ => toNormal p.1 (R.lift.rayPoint p.1 i z p.2)) (0, 0) :=
    c3b_analyticAt_toNormal_comp htoNormal_an hη analyticAt_fst rfl hray_an (by rw [hx00]; exact hbase_ρ₀)
  have hds0_an := c3b_slice_eps (c3b_jt_param_deriv jetCalc hgeo0_an)
  have hs0_0 : p59PhysicalAffineParam R affineSlope physicalHitTime 0 i z 0 = 0 := by
    rw [c3b_jt_eval_zero jetCalc N hs0_eq_orig, horig0]
  have hy_pi : AnalyticAt ℂ y_st 0 := AnalyticAt.pi hy_an
  have hk_pi : AnalyticAt ℂ k_st 0 := AnalyticAt.pi hk_an
  have hσ2_ds0 : jetTrunc N (fun ε => R.lift.density ε (x0 ε) ^ 2) *
      jetTrunc N (fun ε => deriv (p59PhysicalAffineParam R affineSlope physicalHitTime ε i z) 0) =
      jetTrunc N (fun ε => affineSlope ε i z) := by
    have h1 : (fun ε => deriv (p59PhysicalAffineParam R affineSlope physicalHitTime ε i z) 0) =
        fun ε => affineSlope ε i z * deriv (sourceReadoutAffineOffset R ε i z) 0 := funext fun ε => by
      unfold p59PhysicalAffineParam; rw [deriv_const_mul_field']; dsimp only; rw [deriv_sub_const]
    rw [h1, c3b_jt_mul jetCalc N hslope_an (c3b_slice_eps (c3b_jt_param_deriv jetCalc hoff_an)), h0d.2.2.2.2.2.1]
    have hdinv2 : AnalyticAt ℂ (fun ε => (R.lift.density ε (x0 ε))⁻¹ ^ 2) 0 :=
      ((hdens_an.fun_inv h0d.2.2.1).fun_mul (hdens_an.fun_inv h0d.2.2.1)).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
    have hprod1 : jetTrunc N (fun ε => R.lift.density ε (x0 ε) ^ 2) * jetTrunc N (fun ε => (R.lift.density ε (x0 ε))⁻¹ ^ 2) = 1 := by
      rw [← c3b_jt_mul jetCalc N hdens_sq_an hdinv2, ← c3b_jt_one jetCalc N]
      apply c3b_jt_congr jetCalc N
      filter_upwards [hdens_an.continuousAt.eventually_ne h0d.2.2.1] with ε hε
      have hε' : R.lift.density ε (x0 ε) ≠ 0 := hε; field_simp [hε']
    calc jetTrunc N (fun ε => R.lift.density ε (x0 ε) ^ 2) *
          (jetTrunc N (fun ε => affineSlope ε i z) * jetTrunc N (fun ε => (R.lift.density ε (x0 ε))⁻¹ ^ 2))
        = (jetTrunc N (fun ε => R.lift.density ε (x0 ε) ^ 2) * jetTrunc N (fun ε => (R.lift.density ε (x0 ε))⁻¹ ^ 2)) *
            jetTrunc N (fun ε => affineSlope ε i z) := by ring
      _ = jetTrunc N (fun ε => affineSlope ε i z) := by rw [hprod1, one_mul]
  intro a
  have hdtn_an := c3b_slice_eps (c3b_analyticAt_deriv_vec jetCalc htn_an a)
  have hdγ_o_an : AnalyticAt ℂ (fun ε => deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z) a) 0 :=
    c3b_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_id rfl hy_pi hy0_lt hk_pi hk0_lt
      horig_an (by simpa [horig0] using hT_pos) a
  have hdγs_an : AnalyticAt ℂ (fun ε => deriv (γ_hit ε (y_st ε) (k_st ε)) (p59PhysicalAffineParam R affineSlope physicalHitTime ε i z 0) a) 0 :=
    c3b_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_id rfl hy_pi hy0_lt hk_pi hk0_lt
      (c3b_slice_eps hgeo0_an) (by simpa [hs0_0] using hT_pos) a
  have hdγ_eq : jetTrunc N (fun ε => deriv (γ_hit ε (y_st ε) (k_st ε)) (p59PhysicalAffineParam R affineSlope physicalHitTime ε i z 0) a) =
      jetTrunc N (fun ε => deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z) a) :=
    c3b_comp_congr_1 compCong N
      (fun p : ℂ × ℂ => deriv (γ_hit p.1 (y_st p.1) (k_st p.1)) p.2 a)
      (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z 0) (fun ε => affineOrigin ε i z)
      (0 : ℂ) hs0_0
      (c3b_slice_eps hgeo0_an) horig_an
      (c3b_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_fst rfl
        (c3b_fst_comp hy_pi) hy0_lt (c3b_fst_comp hk_pi) hk0_lt
        analyticAt_snd (by simpa using hT_pos) a)
      hs0_eq_orig
  rw [c3b_jt_mul jetCalc N hdens_sq_an hdtn_an, hgeo0_vel a, c3b_jt_mul jetCalc N hds0_an hdγs_an,
    ← mul_assoc, hσ2_ds0, hdγ_eq, ← c3b_jt_mul jetCalc N hslope_an hdγ_o_an]

private theorem c3b_single_chart_T_clause
    (trLin : T_4_2_tractor_linear)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit ρ_ray : ℝ}
    {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (Q_mat M_J B : ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hAn : IsAnalyticSourceReadout C R) (hSel : IsStrictSourceSelectedTractorV2 Λ C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hdom : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hx0_an : ∀ a, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z 0 a) 0)
    (hx00 : R.lift.rayPoint 0 i z 0 = ft2RayBase i z)
    (hbase_lt : ‖ft2RayBase i z‖ < R_hit)
    (hy_an : ∀ a, AnalyticAt ℂ (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hy0_lt : ‖hitBase (P.physicalChart i) (chartToPhysical 0 i z)‖ < R_hit)
    (hk_an : ∀ a, AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hk0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (chartToPhysical 0 i z)‖ < 5)
    (hslope_an : AnalyticAt ℂ (fun ε => affineSlope ε i z) 0)
    (horig_an : AnalyticAt ℂ (fun ε => affineOrigin ε i z) 0) (horig0 : affineOrigin 0 i z = 0)
    (hQ_an : ∀ l m, AnalyticAt ℂ (fun ε => Q_mat ε l m) 0)
    (hMJ_an : ∀ l m, AnalyticAt ℂ (fun ε => M_J ε l m) 0)
    (hB_an : ∀ l m, AnalyticAt ℂ (fun ε => B ε l m) 0)
    (hBMQ : ∀ ε, B ε = Q_mat ε * M_J ε)
    (hMJ_def : ∀ ε, M_J ε = trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z 0)))
    (hvec_eq : ∀ a : Index,
      jetTrunc N (fun ε => R.lift.density ε (R.lift.rayPoint ε i z 0) ^ 2 *
          deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) 0 a) =
      jetTrunc N (fun ε => affineSlope ε i z *
          deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
            (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)))
            (affineOrigin ε i z) a))
    (hθ_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      (Q_mat ε).mulVec (trTheta (deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
        (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (affineOrigin ε i z))) =
      tractorT P.physicalChart i (chartToPhysical ε i z)) :
    ∀ q : Fin 6,
      jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, _, U) => ((B ε).mulVec (U i z)) q) =
        jetTrunc N (fun ε => affineSlope ε i z * tractorT P.physicalChart i (chartToPhysical ε i z) q) := by
  let c := P.physicalChart i
  let y_st : ℂ → MPt := fun ε => hitBase c (chartToPhysical ε i z)
  let k_st : ℂ → MPt := fun ε => canonDir (F_hit ε) c (chartToPhysical ε i z)
  let x0 : ℂ → MPt := fun ε => R.lift.rayPoint ε i z 0
  have hT_pos : 0 < T_hit := hρray.trans hρT
  have hbase_ρ₀ : ft2RayBase i z ∈ Metric.ball (0 : MPt) ρ₀ :=
    Metric.ball_subset_ball hRρ.le (c3b_mem_ball_zero.2 hbase_lt)
  have htr_z := hSel.1.1 i z hz; have hst_z := hSel.1.2 i z hz
  have h0d := htr_z.2.2.2.2.2.2.2.2.2 0 htr_z.2.2.1
  have hdens_an := c3b_slice_eps h0d.1
  have hdens_sq_an : AnalyticAt ℂ (fun ε => R.lift.density ε (x0 ε) ^ 2) 0 :=
    (hdens_an.fun_mul hdens_an).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
  have hray_an := AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hz) 0 (hdom i z hz (Metric.mem_ball_self hρray))).1
  have hdx_an : ∀ a, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) 0 a) 0 :=
    fun a => c3b_slice_eps (c3b_analyticAt_deriv_vec jetCalc hray_an a)
  have hkphys_an : ∀ r : Fin 6, AnalyticAt ℂ (fun ε => trTheta (R.lift.density ε (x0 ε) ^ 2 • deriv (R.lift.rayPoint ε i z) 0) r) 0 := fun r => by
    unfold trTheta trVec; fin_cases r
    · exact analyticAt_const
    · exact hdens_sq_an.fun_mul (hdx_an (0, 0))
    · exact hdens_sq_an.fun_mul (hdx_an (0, 1))
    · exact hdens_sq_an.fun_mul (hdx_an (1, 0))
    · exact hdens_sq_an.fun_mul (hdx_an (1, 1))
    · exact analyticAt_const
  have hdγ_o_an : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z) a) 0 :=
    c3b_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_id rfl (AnalyticAt.pi hy_an) hy0_lt
      (AnalyticAt.pi hk_an) hk0_lt horig_an (by simpa [horig0] using hT_pos)
  have hMJ_T : ∀ r : Fin 6,
      jetTrunc N (fun ε => (M_J ε).mulVec (trTheta (R.lift.density ε (x0 ε) ^ 2 • deriv (R.lift.rayPoint ε i z) 0)) r) =
      jetTrunc N (fun ε => affineSlope ε i z * trTheta (deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z)) r) := fun r => by
    have hL_ev : (fun ε => (M_J ε).mulVec (trTheta (R.lift.density ε (x0 ε) ^ 2 • deriv (R.lift.rayPoint ε i z) 0)) r) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => trTheta (R.lift.density ε (x0 ε) ^ 2 • deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) 0) r := by
      filter_upwards [(continuousAt_id.prodMk (AnalyticAt.pi hx0_an).continuousAt).eventually
          (((Metric.isOpen_ball (x := (0 : ℂ)) (ε := η)).prod
            (Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀))).mem_nhds
            ⟨Metric.mem_ball_self hη, by change R.lift.rayPoint 0 i z 0 ∈ Metric.ball (0 : MPt) ρ₀; rw [hx00]; exact hbase_ρ₀⟩),
        (continuousAt_id.prodMk continuousAt_const).eventually hray_an.eventually_analyticAt] with ε hε1 hε2
      rw [hMJ_def ε, c3b_trFrame_trTheta trLin, Matrix.mulVec_smul]
      have hdv : (p59FderivMatrix (toNormal ε) (x0 ε)).mulVec (deriv (R.lift.rayPoint ε i z) 0) =
          deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) 0 := by
        have htoN_d : DifferentiableAt ℂ (toNormal ε) (x0 ε) := (c3b_slice_x (htoNormal_an _ hε1)).differentiableAt
        have hray_d : DifferentiableAt ℂ (R.lift.rayPoint ε i z) 0 := (c3b_slice_x hε2).differentiableAt
        have hdv0 : deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) 0 =
            fderiv ℂ (toNormal ε) (x0 ε) (deriv (R.lift.rayPoint ε i z) 0) :=
          (htoN_d.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hray_d.hasDerivAt).deriv
        rw [hdv0]
        funext a
        have hv : deriv (R.lift.rayPoint ε i z) 0 = ∑ b : Index, deriv (R.lift.rayPoint ε i z) 0 b • (Pi.single b 1 : MPt) :=
          funext fun c => by simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv, map_sum]
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, p59FderivMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hdv]
    rw [c3b_jt_congr jetCalc N hL_ev]
    fin_cases r
    · simp [trTheta, trVec]
    · exact hvec_eq (0, 0)
    · exact hvec_eq (0, 1)
    · exact hvec_eq (1, 0)
    · exact hvec_eq (1, 1)
    · simp [trTheta, trVec]
  have hR_an : ∀ r : Fin 6, AnalyticAt ℂ (fun ε => affineSlope ε i z * trTheta (deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z)) r) 0 := fun r => by
    unfold trTheta trVec; fin_cases r
    · exact hslope_an.fun_mul analyticAt_const
    · exact hslope_an.fun_mul (hdγ_o_an (0, 0))
    · exact hslope_an.fun_mul (hdγ_o_an (0, 1))
    · exact hslope_an.fun_mul (hdγ_o_an (1, 0))
    · exact hslope_an.fun_mul (hdγ_o_an (1, 1))
    · exact hslope_an.fun_mul analyticAt_const
  intro q
  have h1 := c3b_jt_mulVec_congr jetCalc N hB_an hB_an (fun r => c3b_slice_eps (hAn.2.2.2.2.2.2 i z hz r).2.2.2) hkphys_an (fun _ _ => rfl) hst_z.2.2.2.2.2.2.2.2.2 q
  have h2 : jetTrunc N (fun ε => (B ε).mulVec (trTheta (R.lift.density ε (x0 ε) ^ 2 • deriv (R.lift.rayPoint ε i z) 0)) q) =
      jetTrunc N (fun ε => (Q_mat ε).mulVec (fun r => affineSlope ε i z * trTheta (deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z)) r) q) := by
    have hassoc : (fun ε => (B ε).mulVec (trTheta (R.lift.density ε (x0 ε) ^ 2 • deriv (R.lift.rayPoint ε i z) 0)) q) =
        fun ε => (Q_mat ε).mulVec ((M_J ε).mulVec (trTheta (R.lift.density ε (x0 ε) ^ 2 • deriv (R.lift.rayPoint ε i z) 0))) q :=
      funext fun ε => by rw [hBMQ ε, Matrix.mulVec_mulVec]
    rw [hassoc]
    exact c3b_jt_mulVec_congr jetCalc N hQ_an hQ_an
      (c3b_analyticAt_mulVec hMJ_an hkphys_an) hR_an (fun _ _ => rfl) hMJ_T q
  have h3 : (fun ε => (Q_mat ε).mulVec (fun r => affineSlope ε i z * trTheta (deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z)) r) q) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => affineSlope ε i z * tractorT P.physicalChart i (chartToPhysical ε i z) q :=
    hθ_ev.mono fun ε hε => by
      change ((Q_mat ε).mulVec (affineSlope ε i z • trTheta (deriv (γ_hit ε (y_st ε) (k_st ε)) (affineOrigin ε i z)))) q = _
      rw [Matrix.mulVec_smul, hε]; rfl
  exact h1.trans (h2.trans (c3b_jt_congr jetCalc N h3))

private theorem c3b_single_chart_pos_clause
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (B : ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hAn : IsAnalyticSourceReadout C R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hw_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => chartToPhysical ε i z q) 0)
    (hslope_an : AnalyticAt ℂ (fun ε => affineSlope ε i z) 0)
    (horig_an : AnalyticAt ℂ (fun ε => affineOrigin ε i z) 0)
    (hoffh_an : AnalyticAt ℂ (fun ε => sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z)) 0)
    (hB_an : ∀ l m, AnalyticAt ℂ (fun ε => B ε l m) 0)
    (horig_eq : jetTrunc N (fun ε => affineOrigin ε i z) = jetTrunc N (fun ε =>
      -sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) * affineSlope ε i z))
    (hY_clause : ∀ q : Fin 6,
      jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, V, _) => ((B ε).mulVec (V i z)) q) =
      jetTrunc N (fun ε => trX q + affineOrigin ε i z * tractorT P.physicalChart i (chartToPhysical ε i z) q))
    (hT_clause : ∀ q : Fin 6,
      jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, _, U) => ((B ε).mulVec (U i z)) q) =
      jetTrunc N (fun ε => affineSlope ε i z * tractorT P.physicalChart i (chartToPhysical ε i z) q)) :
    ∀ q : Fin 6,
      jetTrunc N (fun ε => ((B ε).mulVec (sourceReadoutPosition R ε i z (physicalHitTime ε i z))) q) =
        jetTrunc N (fun _ => trX q) := fun q => by
  have hBV_an : AnalyticAt ℂ (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, V, _) => ((B ε).mulVec (V i z)) q) 0 :=
    (c3b_analyticAt_mulVec hB_an (fun k => c3b_slice_eps (hAn.2.2.2.2.2.2 i z hz k).2.2.1) q).congr
      (Filter.Eventually.of_forall fun ε => by rcases R.lift.raw ε with ⟨_, _, _, _, _, _, _, _, _, V, _⟩; rfl)
  have hBU_an : AnalyticAt ℂ (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, _, U) => ((B ε).mulVec (U i z)) q) 0 :=
    (c3b_analyticAt_mulVec hB_an (fun k => c3b_slice_eps (hAn.2.2.2.2.2.2 i z hz k).2.2.2) q).congr
      (Filter.Eventually.of_forall fun ε => by rcases R.lift.raw ε with ⟨_, _, _, _, _, _, _, _, _, _, U⟩; rfl)
  have htrT_an : AnalyticAt ℂ (fun ε => tractorT P.physicalChart i (chartToPhysical ε i z) q) 0 := by
    unfold tractorT trTheta trVec; fin_cases q <;> first | exact analyticAt_const | exact c3b_analyticAt_nullDir hw_an _
  have hsplit : (fun ε => ((B ε).mulVec (sourceReadoutPosition R ε i z (physicalHitTime ε i z))) q) =
      fun ε => (match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, V, _) => ((B ε).mulVec (V i z)) q) +
        sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) *
          (match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, _, U) => ((B ε).mulVec (U i z)) q) := funext fun ε => by
    unfold sourceReadoutPosition; rcases R.lift.raw ε with ⟨_, _, _, _, _, _, _, _, _, V, U⟩; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hsplit, c3b_jt_add jetCalc N hBV_an (hoffh_an.fun_mul hBU_an), c3b_jt_mul jetCalc N hoffh_an hBU_an,
    hY_clause q, hT_clause q, c3b_jt_add jetCalc N analyticAt_const (horig_an.fun_mul htrT_an),
    c3b_jt_mul jetCalc N horig_an htrT_an, c3b_jt_mul jetCalc N hslope_an htrT_an,
    horig_eq, c3b_jt_mul jetCalc N hoffh_an.fun_neg hslope_an, c3b_jt_neg jetCalc N hoffh_an]; ring

private theorem c3b_single_chart_IY_clauses
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt} {affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (B : ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hAn : IsAnalyticSourceReadout C R) (hSel : IsStrictSourceSelectedTractorV2 Λ C R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (hB_an : ∀ l m, AnalyticAt ℂ (fun ε => B ε l m) 0)
    (hIY_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      (B ε).mulVec (trI (ε * Λ)) = trI (ε * Λ) ∧
      (B ε).mulVec trX = trX + affineOrigin ε i z • tractorT P.physicalChart i (chartToPhysical ε i z)) :
    (∀ q : Fin 6,
      jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, I, _, _) => ((B ε).mulVec (I i z)) q) =
      jetTrunc N (fun ε => trI (ε * Λ) q)) ∧
    (∀ q : Fin 6,
      jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, V, _) => ((B ε).mulVec (V i z)) q) =
      jetTrunc N (fun ε => trX q + affineOrigin ε i z * tractorT P.physicalChart i (chartToPhysical ε i z) q)) := by
  have hst_z := hSel.1.2 i z hz
  let I_src : ℂ → Fin 6 → ℂ := fun ε r => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, I, _, _) => I i z r
  let V_src : ℂ → Fin 6 → ℂ := fun ε r => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, V, _) => V i z r
  have hI_an : ∀ r : Fin 6, AnalyticAt ℂ (fun ε => I_src ε r) 0 := fun r =>
    c3b_slice_eps (hAn.2.2.2.2.2.2 i z hz r).2.1
  have hV_an : ∀ r : Fin 6, AnalyticAt ℂ (fun ε => V_src ε r) 0 := fun r =>
    c3b_slice_eps (hAn.2.2.2.2.2.2 i z hz r).2.2.1
  have htrI_an : ∀ r : Fin 6, AnalyticAt ℂ (fun ε => trI (ε * Λ) r) 0 := fun r => by
    unfold trI trVec; fin_cases r <;> first | exact analyticAt_const | exact (analyticAt_id.fun_mul analyticAt_const).fun_neg.fun_div analyticAt_const (by norm_num)
  have htrX_an : ∀ r : Fin 6, AnalyticAt ℂ (fun _ : ℂ => trX r) 0 := fun _ => analyticAt_const
  have hI_eq : ∀ r : Fin 6, jetTrunc N (fun ε => I_src ε r) = jetTrunc N (fun ε => trI (ε * Λ) r) := hst_z.2.2.2.2.2.2.2.1
  have hV_eq : ∀ r : Fin 6, jetTrunc N (fun ε => V_src ε r) = jetTrunc N (fun _ : ℂ => trX r) := hst_z.2.2.2.2.2.2.2.2.1
  refine ⟨fun q => ?_, fun q => ?_⟩
  · have hI_rew : (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, I, _, _) => ((B ε).mulVec (I i z)) q) =
        fun ε => ((B ε).mulVec (I_src ε)) q := rfl
    rw [hI_rew]
    exact (c3b_jt_mulVec_congr jetCalc N (A₁ := B) (A₂ := B) (v₁ := I_src) (v₂ := fun ε => trI (ε * Λ))
      hB_an hB_an hI_an htrI_an (fun _ _ => rfl) hI_eq q).trans
      (c3b_jt_congr jetCalc N (hIY_ev.mono fun ε hε => congrFun hε.1 q))
  · have hV_rew : (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, V, _) => ((B ε).mulVec (V i z)) q) =
        fun ε => ((B ε).mulVec (V_src ε)) q := rfl
    rw [hV_rew]
    exact (c3b_jt_mulVec_congr jetCalc N (A₁ := B) (A₂ := B) (v₁ := V_src) (v₂ := fun _ => trX)
      hB_an hB_an hV_an htrX_an (fun _ _ => rfl) hV_eq q).trans
      (c3b_jt_congr jetCalc N (hIY_ev.mono fun ε hε => congrFun hε.2 q))

private theorem c3b_single_chart_tractor
    (c2 : T_5_9_isometry_geodesic_tractor_v1)
    (trFrameMatThm : T_4_2_tractor_frame_matrix)
    (trLin : T_4_2_tractor_linear)
    (trPar : T_4_2_tractor_transport_parallel)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hAn : IsAnalyticSourceReadout C R) (hSel : IsStrictSourceSelectedTractorV2 Λ C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hR2 : R_big < 2)
    (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hdom : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hg_off_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) ρ₀))
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hA_tr_an : ∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsMarkedRadialNormalOn (g_off ε) ρ₀ ∧
      (∀ x ∈ Metric.ball (0 : MPt) ρ₀, ∀ a b : Index,
        ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b = R.lift.rawMetric ε x a b) ∧
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε))
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0)
    (hw_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => chartToPhysical ε i z q) 0)
    (hw0 : chartToPhysical 0 i z = generationFlatToPhysical z)
    (hslope_an : AnalyticAt ℂ (fun ε => affineSlope ε i z) 0)
    (horig_an : AnalyticAt ℂ (fun ε => affineOrigin ε i z) 0) (horig0 : affineOrigin 0 i z = 0)
    (horig_eq : jetTrunc N (fun ε => affineOrigin ε i z) = jetTrunc N (fun ε =>
      -sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) * affineSlope ε i z))
    (hgeo0 : let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
      s 0 0 ∈ Metric.ball (0 : ℂ) T_hit ∧ AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, 0) ∧
      ∀ a : Index,
        jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z 0) a) =
          jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
            (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε 0) a) ∧
        jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) 0 a) =
          jetTrunc N (fun ε => deriv (s ε) 0 *
            deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε 0) a)) :
    let c := P.physicalChart i
    let B : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε =>
      (trFrameMat (F_hit ε (hitBase c (chartToPhysical ε i z))))⁻¹ *
        (A_tr ε (hitBase c (chartToPhysical ε i z))
          (canonDir (F_hit ε) c (chartToPhysical ε i z)) (affineOrigin ε i z))⁻¹ *
        trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z 0))
    (B 0).det ≠ 0 ∧
    (∀ q r : Fin 6,
      jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, H, _, _, _) => H i z q r) =
      jetTrunc N (fun ε => ((B ε).transpose * trFormMatAt FixedTangent.metric * B ε) q r)) ∧
    ∀ q : Fin 6,
      (jetTrunc N (fun ε => ((B ε).mulVec (sourceReadoutPosition R ε i z (physicalHitTime ε i z))) q) =
        jetTrunc N (fun _ => trX q)) ∧
      (jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, I, _, _) => ((B ε).mulVec (I i z)) q) =
        jetTrunc N (fun ε => trI (ε * Λ) q)) ∧
      (jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, V, _) => ((B ε).mulVec (V i z)) q) =
        jetTrunc N (fun ε => trX q + affineOrigin ε i z * tractorT P.physicalChart i (chartToPhysical ε i z) q)) ∧
      (jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, _, _, _, _, U) => ((B ε).mulVec (U i z)) q) =
        jetTrunc N (fun ε => affineSlope ε i z * tractorT P.physicalChart i (chartToPhysical ε i z) q)) := by
  intro c B
  have hpw := c3b_single_chart_pointwise c2 trFrameMatThm trLin trPar jetCalc hP hη hRρ hρray hρT hδlt hRlt hR2
    hChart hBig hg_off_an htoNormal_an hF_hit_an hA_tr_an hg_off_0 hF_hit_0 hHitFlow hz hw_an hw0 horig_an horig0
  obtain ⟨hB0_det, hMFinv_an, hP0inv_an, hMJ_an, hB_an, hpt_ev⟩ := hpw
  have hz_tube : z ∈ k5Tube δ_sm R_sm := hChart i hz
  have hB_big := hBig i z (c3b_closure_k5Tube_subset hδlt hRlt (subset_closure hz_tube))
  have hbase_ρ₀ : ft2RayBase i z ∈ Metric.ball (0 : MPt) ρ₀ := Metric.ball_subset_ball hRρ.le (c3b_mem_ball_zero.2 hB_big.2.2)
  have hT_pos : 0 < T_hit := hρray.trans hρT
  let y_st : ℂ → MPt := fun ε => hitBase c (chartToPhysical ε i z)
  let k_st : ℂ → MPt := fun ε => canonDir (F_hit ε) c (chartToPhysical ε i z)
  let x0 : ℂ → MPt := fun ε => R.lift.rayPoint ε i z 0
  let M_J : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (p59FderivMatrix (toNormal ε) (x0 ε))
  have hy0 : y_st 0 = ft2RayBase i z := by simp [y_st, hw0, c, hP.2.2.2.1 i, ← c3b_ft2RayBase_eq_hitBase]
  have hy0_lt : ‖y_st 0‖ < R_hit := by rw [hy0]; exact hB_big.2.2
  have hx00 : x0 0 = ft2RayBase i z := hB_big.2.1
  have hy_an := c3b_analyticAt_hitBase (c := c) hw_an
  have hk_an := c3b_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hw_an hy0_lt
  have hk0_lt : ‖k_st 0‖ < 5 := by
    have hk0 : k_st 0 = (F_hit 0 (ft2RayBase i z)).mulVec (nullDir c (-z 2, -z 4)) := by
      dsimp only [k_st, canonDir]
      rw [show hitBase c (chartToPhysical 0 i z) = ft2RayBase i z from hy0, hw0]; rfl
    rw [hk0]
    exact (hHitFlow 0 (Metric.mem_ball_self hη)).2.2.1.2.2.2.2.2.2.2.1 c (ft2RayBase i z) (-z 2, -z 4) hB_big.2.2
      (by simpa using hz_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hz_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hx0_an : ∀ a, AnalyticAt ℂ (fun ε => x0 ε a) 0 := fun a =>
    c3b_comp (hB_big.1 a) (analyticAt_id.prod (analyticAt_const.prod analyticAt_const)) rfl
  have htr_z := hSel.1.1 i z hz
  have h0d := htr_z.2.2.2.2.2.2.2.2.2 0 htr_z.2.2.1
  have hoff_an : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceReadoutAffineOffset R p.1 i z p.2) (0, 0) :=
    (h0d.2.1 0 1).fun_div ((c3b_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul h0d.1) (mul_ne_zero h0d.2.2.1 h0d.2.2.1)
  have hoffh_an := c3b_slice_curve hoff_an htHit_an htHit0
  have hs0_eq_orig : jetTrunc N (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z 0) =
      jetTrunc N (fun ε => affineOrigin ε i z) := by
    rw [horig_eq]; unfold p59PhysicalAffineParam
    rw [c3b_jt_mul jetCalc N hslope_an ((c3b_slice_eps hoff_an).fun_sub hoffh_an),
      c3b_jt_sub jetCalc N (c3b_slice_eps hoff_an) hoffh_an, htr_z.2.2.2.1, zero_sub,
      c3b_jt_mul jetCalc N hoffh_an.fun_neg hslope_an, c3b_jt_neg jetCalc N hoffh_an]; ring
  have htn_eq_γorig : ∀ a : Index, jetTrunc N (fun ε => toNormal ε (x0 ε) a) =
      jetTrunc N (fun ε => γ_hit ε (y_st ε) (k_st ε) (affineOrigin ε i z) a) := fun a => by
    rw [(hgeo0.2.2 a).1]
    exact c3b_comp_congr_1 compCong N
      (fun p : ℂ × ℂ => γ_hit p.1 (y_st p.1) (k_st p.1) p.2 a)
      (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z 0) (fun ε => affineOrigin ε i z)
      (p59PhysicalAffineParam R affineSlope physicalHitTime 0 i z 0) rfl
      (c3b_slice_eps hgeo0.2.1) horig_an
      (c3b_proj_comp a (c3b_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl
        (c3b_fst_comp (AnalyticAt.pi hy_an)) hy0_lt (c3b_fst_comp (AnalyticAt.pi hk_an)) hk0_lt
        analyticAt_snd (c3b_mem_ball_zero.1 hgeo0.1)))
      hs0_eq_orig
  have hH_clause := c3b_single_chart_H_clause jetCalc compCong hSel hη hRρ hT_pos
    hg_off_an htoNormal_an hγ_hit_an hg_off_0
    (fun y k hy hk => ((hHitFlow 0 (Metric.mem_ball_self hη)).2.2.1.2.2.2.2.2.2.1.2 y k hy hk).1)
    hz hx0_an hx00 hB_big.2.2 hy_an hy0 hk_an hk0_lt horig_an horig0 hMJ_an htn_eq_γorig
    (hpt_ev.mono fun ε hε => ⟨hε.1, hε.2.1, hε.2.2.1⟩)
  obtain ⟨hI_clause, hY_clause⟩ := c3b_single_chart_IY_clauses jetCalc B hAn hSel hz hB_an
    (hpt_ev.mono fun ε hε => ⟨hε.2.2.2.1, hε.2.2.2.2.1⟩)
  have hvec_eq := c3b_single_chart_T_vec jetCalc compCong hAn hSel hη hRρ hρray hρT hdom
    htoNormal_an hγ_hit_an hz hx00 hB_big.2.2 hy_an hy0_lt hk_an hk0_lt
    hslope_an horig_an horig0 hs0_eq_orig hgeo0.2.1 (fun a => (hgeo0.2.2 a).2)
  let Q_mat : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε =>
    (trFrameMat (F_hit ε (y_st ε)))⁻¹ * (A_tr ε (y_st ε) (k_st ε) (affineOrigin ε i z))⁻¹
  have hQ_an : ∀ l m, AnalyticAt ℂ (fun ε => Q_mat ε l m) 0 := c3b_analyticAt_matMul hMFinv_an hP0inv_an
  have hT_clause := c3b_single_chart_T_clause trLin jetCalc Q_mat M_J B hAn hSel hη hRρ hρray hρT hdom
    htoNormal_an hγ_hit_an hz hx0_an hx00 hB_big.2.2 hy_an hy0_lt hk_an hk0_lt
    hslope_an horig_an horig0 hQ_an hMJ_an hB_an (fun _ => rfl) (fun _ => rfl) hvec_eq
    (hpt_ev.mono fun ε hε => by
      dsimp only [Q_mat]; rw [← Matrix.mulVec_mulVec]; exact hε.2.2.2.2.2)
  have hpos_clause := c3b_single_chart_pos_clause jetCalc B hAn hz hw_an hslope_an horig_an hoffh_an
    hB_an horig_eq hY_clause hT_clause
  exact ⟨hB0_det, hH_clause, fun q => ⟨hpos_clause q, hI_clause q, hY_clause q, hT_clause q⟩⟩

/-! ### Part 4: Overlap tractor transition cocycle (split into 3 focused lemmas) -/

private theorem c3b_overlap_flat_ray
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hAn : IsAnalyticSourceReadout C R) (hSel : IsStrictSourceSelectedTractorV2 Λ C R)
    (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hR2 : R_big < 2)
    (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big, R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hRayGeo : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit)
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hγ_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, ∀ v ∈ Metric.ball (0 : Point) 5,
      ∀ t ∈ Metric.ball (0 : ℂ) T_hit, γ_hit 0 x v t = x + t • v)
    (hHitFlow0 : IsHitFlowData (g_off 0) (F_hit 0) (γ_hit 0) ρ₀ R_hit 5 T_hit)
    {i : K5Chart} {z : P9Pt} (hzi : z ∈ C.chart i)
    (hw0 : chartToPhysical 0 i z = generationFlatToPhysical z)
    (hslope0 : affineSlope 0 i z = generationHilbertFrameSign i)
    (hSingle : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
      let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
      s 0 t ∈ Metric.ball (0 : ℂ) T_hit ∧
      ∀ a : Index, jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
        jetTrunc N (fun ε => deriv (s ε) t *
          deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
            (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε t) a)) :
    ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
      R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧ R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) ρ₀ := by
  let c_i := P.physicalChart i
  let y_i0 : MPt := hitBase c_i (chartToPhysical 0 i z)
  let k_i0 : MPt := canonDir (F_hit 0) c_i (chartToPhysical 0 i z)
  have hz_tube := hChart i hzi
  have hz_big := c3b_closure_k5Tube_subset hδlt hRlt (subset_closure hz_tube)
  have hyi0 : y_i0 = ft2RayBase i z := by simp [y_i0, hw0, c_i, hP.2.2.2.1 i, ← c3b_ft2RayBase_eq_hitBase]
  have hyi0_lt : ‖y_i0‖ < R_hit := by rw [hyi0]; exact (hBig i z hz_big).2
  have hki0_lt : ‖k_i0‖ < 5 := by
    have h1 : k_i0 = (F_hit 0 y_i0).mulVec (nullDir c_i (-z 2, -z 4)) := by simp [k_i0, canonDir, y_i0, hw0, hitDir, generationFlatToPhysical]
    rw [h1]; exact hHitFlow0.2.2.2.2.2.2.2.1 c_i y_i0 (-z 2, -z 4) hyi0_lt
      (by simpa using hz_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hz_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hft2_dir : ft2RayDir i z = generationHilbertFrameSign i • k_i0 := by
    have h1 : k_i0 = nullDir c_i (-z 2, -z 4) := by
      dsimp only [k_i0, canonDir]
      rw [show hitBase c_i (chartToPhysical 0 i z) = y_i0 from rfl, hF_hit_0 _ (c3b_mem_ball_zero.2 hyi0_lt),
        Matrix.one_mulVec, hw0]; rfl
    rw [h1]; dsimp only [c_i]; rw [hP.2.2.2.1 i]
    funext u; rcases i with ⟨i1, i2⟩; rcases u with ⟨u1, u2⟩
    cases i1 <;> cases i2 <;> fin_cases u1 <;> fin_cases u2 <;>
      simp [ft2RayDir, ft2Coord, ft2Sign, generationHilbertFrameSign, nullDir, p1Spinor, p1Hat, p1Other]
  have hft2_in : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, ft2RayPoint i z t ∈ Metric.ball (0 : MPt) R_hit := fun t ht => by
    rw [c3b_mem_ball_zero, ft2RayPoint]; rw [c3b_mem_ball_zero] at ht
    calc ‖ft2RayBase i z + t • ft2RayDir i z‖
        ≤ ‖ft2RayBase i z‖ + ‖t‖ * ‖ft2RayDir i z‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ := by gcongr; linarith
      _ < R_hit := (hRayGeo i z hzi).2
  let S : Set ℂ := {t ∈ Metric.ball (0 : ℂ) ρ_ray | R.lift.rayPoint 0 i z t = ft2RayPoint i z t}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t₀ ht₀
    have hray_t₀ : R.lift.rayPoint 0 i z t₀ ∈ Metric.ball (0 : MPt) ρ₀ := by rw [ht₀.2]; exact Metric.ball_subset_ball hRρ.le (hft2_in t₀ ht₀.1)
    have hray_an_t₀ : AnalyticAt ℂ (R.lift.rayPoint 0 i z) t₀ :=
      AnalyticAt.pi fun a => c3b_slice_x ((hAn.2.2.2.1 i z (Or.inl hzi) t₀ ((hRayGeo i z hzi).1 ht₀.1)).1 a)
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds ht₀.1)
        (hray_an_t₀.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hray_t₀)))
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ) fun τ hτ => ⟨(hsub τ hτ).1, ?_⟩
    funext a
    let diff : ℂ → ℂ := fun u => R.lift.rayPoint 0 i z u a - ft2RayPoint i z u a
    have hdiff_d : ∀ u ∈ Metric.ball t₀ δ, DifferentiableAt ℂ diff u := fun u hu => by
      have h1 := (c3b_slice_x ((hAn.2.2.2.1 i z (Or.inl hzi) u ((hRayGeo i z hzi).1 (hsub u hu).1)).1 a)).differentiableAt
      have h2 : HasDerivAt (fun v => ft2RayPoint i z v a) (ft2RayDir i z a) u := by
        simpa [ft2RayPoint] using ((hasDerivAt_id u).mul_const (ft2RayDir i z a)).const_add (ft2RayBase i z a)
      exact h1.fun_sub h2.differentiableAt
    have hdiff_0 : ∀ u ∈ Metric.ball t₀ δ, deriv diff u = 0 := fun u hu => by
      have hu1 := (hsub u hu).1; have hu2 := (hsub u hu).2
      have hray_u : AnalyticAt ℂ (R.lift.rayPoint 0 i z) u :=
        AnalyticAt.pi fun b => c3b_slice_x ((hAn.2.2.2.1 i z (Or.inl hzi) u ((hRayGeo i z hzi).1 hu1)).1 b)
      have h1_d := (c3b_slice_x ((hAn.2.2.2.1 i z (Or.inl hzi) u ((hRayGeo i z hzi).1 hu1)).1 a)).differentiableAt
      have h2_d : HasDerivAt (fun v => ft2RayPoint i z v a) (ft2RayDir i z a) u := by
        simpa [ft2RayPoint] using ((hasDerivAt_id u).mul_const (ft2RayDir i z a)).const_add (ft2RayBase i z a)
      have hder_eq : deriv (fun v => toNormal 0 (R.lift.rayPoint 0 i z v)) u a = deriv (fun v => R.lift.rayPoint 0 i z v a) u := by
        have hev : (fun v => toNormal 0 (R.lift.rayPoint 0 i z v)) =ᶠ[𝓝 u] R.lift.rayPoint 0 i z := by
          filter_upwards [hray_u.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hu2)] with v hv; exact (hg_off_0 _ hv).2
        rw [Filter.EventuallyEq.deriv_eq hev, ← c3b_deriv_apply hray_u.differentiableAt a]
      have hs_der : deriv (fun τ => p59PhysicalAffineParam R affineSlope physicalHitTime 0 i z τ) u = generationHilbertFrameSign i := by
        have hd0 := c3b_jt_eval_zero jetCalc N ((hSel.1.1 i z hzi).2.2.2.2.2.2.2.2.2 u ((hRayGeo i z hzi).1 hu1)).2.2.2.2.2.1
        have hdens1 : sourceRayDensity R.lift 0 i z u = 1 := hDens0 _ hu2
        simp only [p59PhysicalAffineParam, deriv_const_mul_field', deriv_sub_const, hslope0, hd0, hdens1, inv_one, one_pow, mul_one]
      have hγ_der : deriv (γ_hit 0 y_i0 k_i0) (p59PhysicalAffineParam R affineSlope physicalHitTime 0 i z u) = k_i0 := by
        have hev : γ_hit 0 y_i0 k_i0 =ᶠ[𝓝 (p59PhysicalAffineParam R affineSlope physicalHitTime 0 i z u)] fun v => y_i0 + v • k_i0 :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hSingle u hu1).1)
            fun v hv => hγ_hit_0 y_i0 (c3b_mem_ball_zero.2 hyi0_lt) k_i0 (c3b_mem_ball_zero.2 hki0_lt) v hv
        have hd : HasDerivAt (fun v : ℂ => y_i0 + v • k_i0) k_i0 (p59PhysicalAffineParam R affineSlope physicalHitTime 0 i z u) := by
          simpa using ((hasDerivAt_id (p59PhysicalAffineParam R affineSlope physicalHitTime 0 i z u)).smul_const k_i0).const_add y_i0
        exact (hd.congr_of_eventuallyEq hev).deriv
      have hder_r : deriv (fun v => R.lift.rayPoint 0 i z v a) u = ft2RayDir i z a := by
        rw [← hder_eq, c3b_jt_eval_zero jetCalc N ((hSingle u hu1).2 a), hs_der, hγ_der, hft2_dir]; rfl
      change deriv (fun v => R.lift.rayPoint 0 i z v a - ft2RayPoint i z v a) u = 0
      rw [deriv_fun_sub h1_d h2_d.differentiableAt, hder_r, h2_d.deriv, sub_self]
    have hconst := jetCalc.2.1.2.2.2.2.1 hδ hdiff_d hdiff_0 τ hτ
    have h0_eq : diff t₀ = 0 := by simp [diff, ht₀.2]
    rw [h0_eq] at hconst; exact sub_eq_zero.1 hconst
  have hSc_open : IsOpen (Metric.ball (0 : ℂ) ρ_ray \ S) := by
    have hrew : Metric.ball (0 : ℂ) ρ_ray \ S = {t ∈ Metric.ball (0 : ℂ) ρ_ray | R.lift.rayPoint 0 i z t ≠ ft2RayPoint i z t} := by
      ext t; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, S, not_and]; tauto
    rw [hrew, isOpen_iff_mem_nhds]; intro t ht
    have hcont1 : ContinuousAt (R.lift.rayPoint 0 i z) t :=
      (AnalyticAt.pi fun a => c3b_slice_x ((hAn.2.2.2.1 i z (Or.inl hzi) t ((hRayGeo i z hzi).1 ht.1)).1 a)).continuousAt
    have hcont2 : ContinuousAt (fun v : ℂ => ft2RayPoint i z v) t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds ht.1)
      ((hcont1.prodMk hcont2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds ht.2))
  have h0S : (0 : ℂ) ∈ S := ⟨Metric.mem_ball_self hρray, by simp [ft2RayPoint, (hBig i z hz_big).1]⟩
  have hsub_all : Metric.ball (0 : ℂ) ρ_ray ⊆ S := by
    by_contra hnot; obtain ⟨t, ht_b, ht_nS⟩ := Set.not_subset.1 hnot
    obtain ⟨u, _, hu1, _, hu2⟩ := (convex_ball (0 : ℂ) ρ_ray).isPreconnected S (Metric.ball (0 : ℂ) ρ_ray \ S)
      hS_open hSc_open (fun u hu => by by_cases h : u ∈ S; exact Or.inl h; exact Or.inr ⟨hu, h⟩)
      ⟨0, Metric.mem_ball_self hρray, h0S⟩ ⟨t, ht_b, ht_b, ht_nS⟩
    exact hu2 hu1
  intro t ht; have hts := hsub_all ht
  exact ⟨hts.2, Metric.ball_subset_ball hRρ.le (by rw [hts.2]; exact hft2_in t ht)⟩

private theorem c3b_shifted_single_clause
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit ρ_ray : ℝ}
    {toNormal : ℂ → MPt → MPt} {F_hit : ℂ → Point → Matrix Index Index ℂ}
    {γ_hit : ℂ → Point → Point → ℂ → Point}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope : ℂ → K5Chart → P9Pt → ℂ}
    (hAn : IsAnalyticSourceReadout C R)
    (hη : 0 < η)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    {i : K5Chart} {z : P9Pt} (hzi : z ∈ C.chart i)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hray_in_ρ₀ : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) ρ₀)
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0)
    (hyi_an : ∀ a, AnalyticAt ℂ (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hki_an : ∀ a, AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hyi0_lt : ‖hitBase (P.physicalChart i) (chartToPhysical 0 i z)‖ < R_hit)
    (hki0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (chartToPhysical 0 i z)‖ < 5)
    (hSingle : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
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
    {τ : ℂ} (hτ : τ ∈ Metric.ball (0 : ℂ) ρ_ray) (a : Index) :
    let y_i : ℂ → MPt := fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z)
    let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)
    let x_shift : ℂ → ℂ → MPt := fun ε u => R.lift.rayPoint ε i z (physicalHitTime ε i z + u)
    let s_shift : ℂ → ℂ → ℂ := fun ε u => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z (physicalHitTime ε i z + u)
    jetTrunc N (fun ε => toNormal ε (x_shift ε τ) a) =
      jetTrunc N (fun ε => γ_hit ε (y_i ε) (k_i ε) (s_shift ε τ) a) ∧
    jetTrunc N (fun ε => deriv (fun u => toNormal ε (x_shift ε u)) τ a) =
      jetTrunc N (fun ε => deriv (s_shift ε) τ * deriv (γ_hit ε (y_i ε) (k_i ε)) (s_shift ε τ) a) := by
  intro y_i k_i x_shift s_shift
  let s_i : ℂ → ℂ → ℂ := fun ε u => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z u
  have ht_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z + τ) 0 := htHit_an.fun_add analyticAt_const
  have ht_0 : physicalHitTime 0 i z + τ = τ := by simp [htHit0]
  have hray_τ : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, τ) :=
    AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hzi) τ (hdom hτ)).1
  have htn_τ : AnalyticAt ℂ (fun v : ℂ × ℂ => toNormal v.1 (R.lift.rayPoint v.1 i z v.2)) (0, τ) :=
    c3b_analyticAt_toNormal_comp htoNormal_an hη analyticAt_fst rfl hray_τ (hray_in_ρ₀ τ hτ)
  have hyi_fst : AnalyticAt ℂ (fun v : ℂ × ℂ => y_i v.1) (0, τ) := c3b_fst_comp (AnalyticAt.pi hyi_an)
  have hki_fst : AnalyticAt ℂ (fun v : ℂ × ℂ => k_i v.1) (0, τ) := c3b_fst_comp (AnalyticAt.pi hki_an)
  have hs_τ : AnalyticAt ℂ (fun v : ℂ × ℂ => s_i v.1 v.2) (0, τ) := (hSingle τ hτ).2.1
  have hs0τ_lt : ‖s_i 0 τ‖ < T_hit := c3b_mem_ball_zero.1 (hSingle τ hτ).1
  refine ⟨?_, ?_⟩
  · have hR1 : AnalyticAt ℂ (fun v : ℂ × ℂ => γ_hit v.1 (y_i v.1) (k_i v.1) (s_i v.1 v.2) a) (0, τ) :=
      (c3b_proj_an a).comp (c3b_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl hyi_fst hyi0_lt hki_fst hki0_lt hs_τ hs0τ_lt)
    exact c3b_jt_comp_eq_1d jetCalc N
      (fun v => toNormal v.1 (R.lift.rayPoint v.1 i z v.2) a)
      (fun v => γ_hit v.1 (y_i v.1) (k_i v.1) (s_i v.1 v.2) a)
      (fun ε => physicalHitTime ε i z + τ) τ ht_0
      ((c3b_proj_an a).comp htn_τ) hR1 ht_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ) fun u hu => ((hSingle u hu).2.2 a).1)
  · have hL_eq : (fun ε => deriv (fun u => toNormal ε (x_shift ε u)) τ a) =
        fun ε => deriv (fun u => toNormal ε (R.lift.rayPoint ε i z u)) (physicalHitTime ε i z + τ) a := funext fun ε =>
      congrFun (c3b_deriv_shift (fun u => toNormal ε (R.lift.rayPoint ε i z u)) (physicalHitTime ε i z) τ) a
    have hR_eq : (fun ε => deriv (s_shift ε) τ * deriv (γ_hit ε (y_i ε) (k_i ε)) (s_shift ε τ) a) =
        fun ε => deriv (s_i ε) (physicalHitTime ε i z + τ) * deriv (γ_hit ε (y_i ε) (k_i ε)) (s_i ε (physicalHitTime ε i z + τ)) a :=
      funext fun ε => by rw [c3b_deriv_shift (s_i ε) (physicalHitTime ε i z) τ]
    rw [hL_eq, hR_eq]
    have hR2 : AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (s_i v.1) v.2 * deriv (γ_hit v.1 (y_i v.1) (k_i v.1)) (s_i v.1 v.2) a) (0, τ) :=
      (c3b_jt_param_deriv jetCalc hs_τ).fun_mul
        (c3b_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_fst rfl hyi_fst hyi0_lt hki_fst hki0_lt hs_τ hs0τ_lt a)
    exact c3b_jt_comp_eq_1d jetCalc N
      (fun v => deriv (fun u => toNormal v.1 (R.lift.rayPoint v.1 i z u)) v.2 a)
      (fun v => deriv (s_i v.1) v.2 * deriv (γ_hit v.1 (y_i v.1) (k_i v.1)) (s_i v.1 v.2) a)
      (fun ε => physicalHitTime ε i z + τ) τ ht_0
      (c3b_analyticAt_deriv_vec jetCalc htn_τ a) hR2 ht_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ) fun u hu => ((hSingle u hu).2.2 a).2)

private theorem c3b_overlap_shifted_step
    (c2 : T_5_9_isometry_geodesic_tractor_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope : ℂ → K5Chart → P9Pt → ℂ}
    (hAn : IsAnalyticSourceReadout C R)
    (hη : 0 < η) (hRhit : 0 < R_hit) (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hg_off_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) ρ₀))
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hA_tr_an : ∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsMarkedRadialNormalOn (g_off ε) ρ₀ ∧
      (∀ x ∈ Metric.ball (0 : MPt) ρ₀, ∀ a b : Index,
        ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b = R.lift.rawMetric ε x a b) ∧
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε))
    {i : K5Chart} {z : P9Pt} (hzi : z ∈ C.chart i)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hray_in_ρ₀ : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) ρ₀)
    {U_i : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (hUi_tr : (∀ t ∈ R.rayDomain i z, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U_i p.1 p.2 a b) (0, t)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), U_i ε 0 = 1) ∧
      (∀ t ∈ R.rayDomain i z, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun τ => (U_i p.1 τ).mulVec u)
          (-trConn (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
            (deriv (R.lift.rayPoint p.1 i z) p.2) ((U_i p.1 p.2).mulVec u)) p.2))
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0)
    (hyi_an : ∀ a, AnalyticAt ℂ (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hki_an : ∀ a, AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hyi0_lt : ‖hitBase (P.physicalChart i) (chartToPhysical 0 i z)‖ < R_hit)
    (hki0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (chartToPhysical 0 i z)‖ < 5)
    (hSingle : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
      let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
      s 0 t ∈ Metric.ball (0 : ℂ) T_hit ∧ AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      ∀ a : Index,
        jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
          jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
            (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε t) a) ∧
        jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
          jetTrunc N (fun ε => deriv (s ε) t *
            deriv (γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))) (s ε t) a)) :
    let y_i : ℂ → MPt := fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z)
    let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)
    let x_shift : ℂ → ℂ → MPt := fun ε τ => R.lift.rayPoint ε i z (physicalHitTime ε i z + τ)
    let s_shift : ℂ → ℂ → ℂ := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z (physicalHitTime ε i z + τ)
    let U_shift : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε τ => U_i ε (physicalHitTime ε i z + τ)
    ∀ τ ∈ Metric.ball (0 : ℂ) ρ_ray, ∀ a b : Fin 6,
      jetTrunc N (fun ε => (trFrameMat (p59FderivMatrix (toNormal ε) (x_shift ε τ)) * U_shift ε τ) a b) =
        jetTrunc N (fun ε => (A_tr ε (y_i ε) (k_i ε) (s_shift ε τ) *
          trFrameMat (p59FderivMatrix (toNormal ε) (x_shift ε 0)) * U_shift ε 0) a b) := by
  intro y_i k_i x_shift s_shift U_shift
  have hT_pos : 0 < T_hit := hρray.trans hρT
  have hshift_map : ∀ τ : ℂ, AnalyticAt ℂ (fun v : ℂ × ℂ => (v.1, physicalHitTime v.1 i z + v.2)) (0, τ) :=
    fun _ => analyticAt_fst.prod ((c3b_fst_comp htHit_an).fun_add analyticAt_snd)
  have hshift_eq_0 : ∀ τ : ℂ, ((0 : ℂ), physicalHitTime 0 i z + τ) = (0, τ) := fun τ => by simp [htHit0]
  apply c2.2.2.1 N Λ (Metric.ball (0 : ℂ) ρ_ray) 0 η ρ₀ ρ₀ R_hit T_hit
    R.lift.rawMetric g_off toNormal γ_hit A_tr x_shift s_shift y_i k_i U_shift
  · exact Metric.isOpen_ball
  · exact (convex_ball (0 : ℂ) ρ_ray).isPreconnected
  · exact Metric.mem_ball_self hρray
  · exact hη
  · exact hRhit.trans hRρ
  · exact hRhit
  · exact hRρ
  · exact hT_pos
  · exact hg_off_an
  · intro y hy; rw [(hg_off_0 y hy).1]; exact (FixedTangent.metricOver_isUnit_det ℂ).ne_zero
  · exact fun ε hε y hy a b => ((hHitFlow ε hε).1.2.2 y hy).2.2.1 a b
  · exact fun ε hε => ⟨(hHitFlow ε hε).2.2.1.2.2.2.2.2.2.1, (hHitFlow ε hε).2.2.2, (hHitFlow ε hε).2.2.1.2.2.2.2.2.2.2.2.1⟩
  · exact hγ_hit_an
  · exact hA_tr_an
  · exact htoNormal_an
  · exact fun ε hε y hy a b => ((hHitFlow ε hε).2.1 y hy a b).symm
  · intro y hy
    have hraw0 : R.lift.rawMetric 0 y = FixedTangent.metric := by
      ext a b; rw [← (hHitFlow 0 (Metric.mem_ball_self hη)).2.1 y hy a b]
      have hJ : ActualNonlinearMetricPullback.jacobian (toNormal 0) y = 1 := by
        ext p q
        have hev : toNormal 0 =ᶠ[𝓝 y] id := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun u hu => (hg_off_0 u hu).2
        have hd : fderiv ℂ (toNormal 0) y = ContinuousLinearMap.id ℂ MPt := ((hasFDerivAt_id y).congr_of_eventuallyEq hev).fderiv
        simp [ActualNonlinearMetricPullback.jacobian, hd, Pi.single_apply, Matrix.one_apply]
      simp [ActualNonlinearMetricPullback.pullback, hJ, (hg_off_0 y hy).2, (hg_off_0 y hy).1]
    rw [hraw0]; exact (FixedTangent.metricOver_isUnit_det ℂ).ne_zero
  · intro τ hτ; have hdomτ := hdom hτ
    refine ⟨fun a => c3b_comp ((hAn.2.2.2.1 i z (Or.inl hzi) τ hdomτ).1 a) (hshift_map τ) (hshift_eq_0 τ),
      c3b_comp (hSingle τ hτ).2.1 (hshift_map τ) (hshift_eq_0 τ),
      fun a b => c3b_comp (hUi_tr.1 τ hdomτ a b) (hshift_map τ) (hshift_eq_0 τ),
      by simpa [x_shift, htHit0] using hray_in_ρ₀ τ hτ,
      by have h1 := hray_in_ρ₀ τ hτ; simpa [x_shift, htHit0, (hg_off_0 _ h1).2] using h1,
      by simpa [s_shift, htHit0] using (hSingle τ hτ).1, ?_⟩
    have hUi_ev : ∀ᶠ q : ℂ × ℂ in 𝓝 ((0 : ℂ), physicalHitTime 0 i z + τ), ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun t => (U_i q.1 t).mulVec u)
          (-trConn (q.1 * Λ) (R.lift.rawMetric q.1) (R.lift.rayPoint q.1 i z q.2)
            (deriv (R.lift.rayPoint q.1 i z) q.2) ((U_i q.1 q.2).mulVec u)) q.2 := by
      rw [hshift_eq_0 τ]; exact hUi_tr.2.2 τ hdomτ
    filter_upwards [(hshift_map τ).continuousAt.eventually hUi_ev] with p hp u
    have hadd : HasDerivAt (fun t => physicalHitTime p.1 i z + t) 1 p.2 :=
      (hasDerivAt_id p.2).const_add (physicalHitTime p.1 i z)
    rw [c3b_hasDerivAt_pi]; intro q
    have hq := (c3b_hasDerivAt_pi.1 (hp u) q).comp p.2 hadd
    simpa only [Function.comp_def, U_shift, x_shift, mul_one,
      c3b_deriv_shift (R.lift.rayPoint p.1 i z) (physicalHitTime p.1 i z) p.2] using hq
  · exact fun a => ⟨hyi_an a, hki_an a⟩
  · exact hyi0_lt
  · exact hki0_lt
  · simp only [s_shift, add_zero, p59PhysicalAffineParam, sub_self, mul_zero]; exact c3b_jt_zero jetCalc N
  · intro τ hτ a
    exact c3b_shifted_single_clause jetCalc hAn hη htoNormal_an hγ_hit_an hzi hdom hray_in_ρ₀
      htHit_an htHit0 hyi_an hki_an hyi0_lt hki0_lt hSingle hτ a

private theorem c3b_overlap_shifted_transport
    (c2 : T_5_9_isometry_geodesic_tractor_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hAn : IsAnalyticSourceReadout C R) (hSel : IsStrictSourceSelectedTractorV2 Λ C R)
    (hη : 0 < η) (hRhit : 0 < R_hit) (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hg_off_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) ρ₀))
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hA_tr_an : ∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsMarkedRadialNormalOn (g_off ε) ρ₀ ∧
      (∀ x ∈ Metric.ball (0 : MPt) ρ₀, ∀ a b : Index,
        ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b = R.lift.rawMetric ε x a b) ∧
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε))
    {i : K5Chart} {z : P9Pt} (hzi : z ∈ C.chart i)
    (hdom : Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (hray_in_ρ₀ : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) ρ₀)
    {U_i : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (hUi_tr : (∀ t ∈ R.rayDomain i z, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U_i p.1 p.2 a b) (0, t)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), U_i ε 0 = 1) ∧
      (∀ t ∈ R.rayDomain i z, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun τ => (U_i p.1 τ).mulVec u)
          (-trConn (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
            (deriv (R.lift.rayPoint p.1 i z) p.2) ((U_i p.1 p.2).mulVec u)) p.2))
    (htHit_an : AnalyticAt ℂ (fun ε => physicalHitTime ε i z) 0) (htHit0 : physicalHitTime 0 i z = 0)
    (hslo_an : AnalyticAt ℂ (fun ε => affineSlope ε i z) 0)
    (horig_an : AnalyticAt ℂ (fun ε => affineOrigin ε i z) 0) (horig0 : affineOrigin 0 i z = 0)
    (hyi_an : ∀ a, AnalyticAt ℂ (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hki_an : ∀ a, AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hyi0_lt : ‖hitBase (P.physicalChart i) (chartToPhysical 0 i z)‖ < R_hit)
    (hki0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (chartToPhysical 0 i z)‖ < 5)
    (horig_eq : jetTrunc N (fun ε => affineOrigin ε i z) = jetTrunc N (fun ε =>
      -sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) * affineSlope ε i z))
    (hSingle : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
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
    {τ_src : ℂ → ℂ} (hτ_an : AnalyticAt ℂ τ_src 0) (hτ_mem : τ_src 0 ∈ Metric.ball (0 : ℂ) ρ_ray) :
    let c_i := P.physicalChart i
    let y_i : ℂ → MPt := fun ε => hitBase c_i (chartToPhysical ε i z)
    let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) c_i (chartToPhysical ε i z)
    let s_i : ℂ → ℂ → ℂ := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
    ∀ a b : Fin 6,
      jetTrunc N (fun ε => (trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε))) * U_i ε (τ_src ε)) a b) =
      jetTrunc N (fun ε => (A_tr ε (y_i ε) (k_i ε) (s_i ε (τ_src ε)) *
        (A_tr ε (y_i ε) (k_i ε) (affineOrigin ε i z))⁻¹ *
        trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z 0))) a b) := by
  intro c_i y_i k_i s_i
  have hT_pos : 0 < T_hit := hρray.trans hρT
  let x_shift : ℂ → ℂ → MPt := fun ε τ => R.lift.rayPoint ε i z (physicalHitTime ε i z + τ)
  let s_shift : ℂ → ℂ → ℂ := fun ε τ => s_i ε (physicalHitTime ε i z + τ)
  let U_shift : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε τ => U_i ε (physicalHitTime ε i z + τ)
  have hshift_map : ∀ τ : ℂ, AnalyticAt ℂ (fun v : ℂ × ℂ => (v.1, physicalHitTime v.1 i z + v.2)) (0, τ) :=
    fun _ => analyticAt_fst.prod ((c3b_fst_comp htHit_an).fun_add analyticAt_snd)
  have hshift_eq_0 : ∀ τ : ℂ, ((0 : ℂ), physicalHitTime 0 i z + τ) = (0, τ) := fun τ => by simp [htHit0]
  have hc2_tr_shift := c3b_overlap_shifted_step c2 jetCalc hAn hη hRhit hRρ hρray hρT
    hg_off_an htoNormal_an hγ_hit_an hA_tr_an hg_off_0 hHitFlow hzi hdom hray_in_ρ₀ hUi_tr
    htHit_an htHit0 hyi_an hki_an hyi0_lt hki0_lt hSingle
  -- Unshift to any `t_fun` with `t_fun 0 ∈ ball 0 ρ_ray`, then eliminate `C_hit` between `0` and `τ_src`!
  let C_hit : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε =>
    trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z (physicalHitTime ε i z))) * U_i ε (physicalHitTime ε i z)
  have hyi_pi : AnalyticAt ℂ y_i 0 := AnalyticAt.pi hyi_an
  have hki_pi : AnalyticAt ℂ k_i 0 := AnalyticAt.pi hki_an
  have hChit_an : ∀ a b, AnalyticAt ℂ (fun ε => C_hit ε a b) 0 := by
    have hxh := c3b_slice_curve (AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hzi) 0 (hdom (Metric.mem_ball_self hρray))).1) htHit_an htHit0
    have hJx := c3b_analyticAt_p59FderivMatrix jetCalc htoNormal_an hη analyticAt_id rfl hxh (by simpa [htHit0] using hray_in_ρ₀ 0 (Metric.mem_ball_self hρray))
    exact c3b_analyticAt_matMul (c3b_analyticAt_trFrameMat hJx)
      (fun k b => c3b_slice_curve (hUi_tr.1 0 (hdom (Metric.mem_ball_self hρray)) k b) htHit_an htHit0)
  have htr_at_t : ∀ t_fun : ℂ → ℂ, AnalyticAt ℂ t_fun 0 → t_fun 0 ∈ Metric.ball (0 : ℂ) ρ_ray → ∀ a b : Fin 6,
      jetTrunc N (fun ε => (trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z (t_fun ε))) * U_i ε (t_fun ε)) a b) =
      jetTrunc N (fun ε => (A_tr ε (y_i ε) (k_i ε) (s_i ε (t_fun ε)) * C_hit ε) a b) := fun t_fun ht_an ht0 a b => by
    let τ_fun : ℂ → ℂ := fun ε => t_fun ε - physicalHitTime ε i z
    have hτf_an : AnalyticAt ℂ τ_fun 0 := ht_an.fun_sub htHit_an
    have hτf0 : τ_fun 0 = t_fun 0 := by simp [τ_fun, htHit0]
    have hxs_an := c3b_comp (AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hzi) (t_fun 0) (hdom ht0)).1) (hshift_map (t_fun 0)) (hshift_eq_0 (t_fun 0))
    have hMJ_s := c3b_analyticAt_trFrameMat (c3b_analyticAt_p59FderivMatrix jetCalc htoNormal_an hη analyticAt_fst rfl hxs_an (by simpa [htHit0] using hray_in_ρ₀ _ ht0))
    have hU_s : ∀ l m, AnalyticAt ℂ (fun v : ℂ × ℂ => U_shift v.1 v.2 l m) (0, t_fun 0) :=
      fun l m => c3b_comp (hUi_tr.1 (t_fun 0) (hdom ht0) l m) (hshift_map (t_fun 0)) (hshift_eq_0 (t_fun 0))
    have hs_sh : AnalyticAt ℂ (fun v : ℂ × ℂ => s_shift v.1 v.2) (0, t_fun 0) :=
      c3b_comp (hSingle (t_fun 0) ht0).2.1 (hshift_map (t_fun 0)) (hshift_eq_0 (t_fun 0))
    have hA_s : ∀ l m, AnalyticAt ℂ (fun v : ℂ × ℂ => A_tr v.1 (y_i v.1) (k_i v.1) (s_shift v.1 v.2) l m) (0, t_fun 0) :=
      c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_fst rfl (c3b_fst_comp hyi_pi) hyi0_lt
        (c3b_fst_comp hki_pi) hki0_lt hs_sh (by simpa [s_shift, htHit0] using c3b_mem_ball_zero.1 (hSingle (t_fun 0) ht0).1)
    have hL_an : AnalyticAt ℂ (fun v : ℂ × ℂ => (trFrameMat (p59FderivMatrix (toNormal v.1) (x_shift v.1 v.2)) * U_shift v.1 v.2) a b) (0, t_fun 0) :=
      c3b_analyticAt_matMul hMJ_s hU_s a b
    have hR_an : AnalyticAt ℂ (fun v : ℂ × ℂ => (A_tr v.1 (y_i v.1) (k_i v.1) (s_shift v.1 v.2) *
        trFrameMat (p59FderivMatrix (toNormal v.1) (x_shift v.1 0)) * U_shift v.1 0) a b) (0, t_fun 0) := by
      have h1 : AnalyticAt ℂ (fun v : ℂ × ℂ => (A_tr v.1 (y_i v.1) (k_i v.1) (s_shift v.1 v.2) * C_hit v.1) a b) (0, t_fun 0) :=
        c3b_analyticAt_matMul hA_s (fun k r => c3b_fst_comp (hChit_an k r)) a b
      simpa only [C_hit, x_shift, U_shift, add_zero, Matrix.mul_assoc] using h1
    have hsub := c3b_jt_comp_eq_1d jetCalc N
      (fun v => (trFrameMat (p59FderivMatrix (toNormal v.1) (x_shift v.1 v.2)) * U_shift v.1 v.2) a b)
      (fun v => (A_tr v.1 (y_i v.1) (k_i v.1) (s_shift v.1 v.2) * trFrameMat (p59FderivMatrix (toNormal v.1) (x_shift v.1 0)) * U_shift v.1 0) a b)
      τ_fun (t_fun 0) hτf0 hL_an hR_an hτf_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht0) fun τ hτ => hc2_tr_shift τ hτ a b)
    simpa only [x_shift, s_shift, U_shift, τ_fun, add_sub_cancel, add_zero, C_hit, Matrix.mul_assoc] using hsub
  let A_i0 : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_i ε) (k_i ε) (affineOrigin ε i z)
  let A_iτ : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_i ε) (k_i ε) (s_i ε (τ_src ε))
  let J0_i : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z 0))
  have hAi0_an : ∀ a b, AnalyticAt ℂ (fun ε => A_i0 ε a b) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt horig_an (by simpa [horig0] using hT_pos)
  have hAi0_0 : A_i0 0 = 1 := by simpa [A_i0, horig0] using ((hHitFlow 0 (Metric.mem_ball_self hη)).2.2.2.2 (y_i 0) (k_i 0) hyi0_lt hki0_lt).1
  have hAi0inv_an := AnalyticMatrixInverse.analyticAt_inverse_component A_i0 hAi0_an (by rw [hAi0_0, Matrix.det_one]; exact one_ne_zero)
  have hAiτ_an : ∀ a b, AnalyticAt ℂ (fun ε => A_iτ ε a b) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt
      (c3b_slice_curve (hSingle (τ_src 0) hτ_mem).2.1 hτ_an) (c3b_mem_ball_zero.1 (hSingle (τ_src 0) hτ_mem).1)
  have hJ0i_an := c3b_analyticAt_trFrameMat (c3b_analyticAt_p59FderivMatrix jetCalc htoNormal_an hη analyticAt_id rfl
    (AnalyticAt.pi fun c => c3b_slice_eps ((hAn.2.2.2.1 i z (Or.inl hzi) 0 (hdom (Metric.mem_ball_self hρray))).1 c))
    (hray_in_ρ₀ 0 (Metric.mem_ball_self hρray)))
  have hs0_eq_orig : jetTrunc N (fun ε => s_i ε 0) = jetTrunc N (fun ε => affineOrigin ε i z) := by
    have htr_z := hSel.1.1 i z hzi; have h0d := htr_z.2.2.2.2.2.2.2.2.2 0 htr_z.2.2.1
    have hoff_an : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceReadoutAffineOffset R p.1 i z p.2) (0, 0) :=
      (h0d.2.1 0 1).fun_div ((c3b_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul h0d.1) (mul_ne_zero h0d.2.2.1 h0d.2.2.1)
    have hoffh_an := c3b_slice_curve hoff_an htHit_an htHit0
    rw [horig_eq]; unfold s_i p59PhysicalAffineParam
    rw [c3b_jt_mul jetCalc N hslo_an ((c3b_slice_eps hoff_an).fun_sub hoffh_an),
      c3b_jt_sub jetCalc N (c3b_slice_eps hoff_an) hoffh_an, htr_z.2.2.2.1, zero_sub,
      c3b_jt_mul jetCalc N hoffh_an.fun_neg hslo_an, c3b_jt_neg jetCalc N hoffh_an]; ring
  have h0_eq : ∀ a b, jetTrunc N (fun ε => J0_i ε a b) = jetTrunc N (fun ε => (A_i0 ε * C_hit ε) a b) := fun a b => by
    have hU0 : (fun ε => (J0_i ε * U_i ε 0) a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => J0_i ε a b := hUi_tr.2.1.mono fun ε hε => by simp [hε]
    rw [← c3b_jt_congr jetCalc N hU0, htr_at_t (fun _ => 0) analyticAt_const (Metric.mem_ball_self hρray) a b]
    have hs0_lt := c3b_mem_ball_zero.1 (hSingle 0 (Metric.mem_ball_self hρray)).1
    have hAs0_eq : ∀ p q, jetTrunc N (fun ε => A_tr ε (y_i ε) (k_i ε) (s_i ε 0) p q) = jetTrunc N (fun ε => A_i0 ε p q) := fun p q =>
      c3b_comp_congr_1 compCong N
        (fun v : ℂ × ℂ => A_tr v.1 (y_i v.1) (k_i v.1) v.2 p q)
        (fun ε => s_i ε 0) (fun ε => affineOrigin ε i z) (s_i 0 0) rfl
        (c3b_slice_eps (hSingle 0 (Metric.mem_ball_self hρray)).2.1) horig_an
        (c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_fst rfl (c3b_fst_comp hyi_pi) hyi0_lt
          (c3b_fst_comp hki_pi) hki0_lt analyticAt_snd hs0_lt p q)
        hs0_eq_orig
    exact c3b_jt_mat_mul_congr jetCalc N
      (c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt
        (c3b_slice_eps (hSingle 0 (Metric.mem_ball_self hρray)).2.1) hs0_lt)
      hAi0_an hChit_an hChit_an hAs0_eq (fun _ _ => rfl) a b
  have hChit_eq : ∀ a b, jetTrunc N (fun ε => C_hit ε a b) = jetTrunc N (fun ε => ((A_i0 ε)⁻¹ * J0_i ε) a b) := fun a b => by
    have hL_ev : (fun ε => C_hit ε a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => ((A_i0 ε)⁻¹ * (A_i0 ε * C_hit ε)) a b := by
      filter_upwards [(AnalyticMatrixInverse.analyticAt_det A_i0 hAi0_an).continuousAt.eventually_ne
          (by rw [hAi0_0, Matrix.det_one]; exact one_ne_zero)] with ε hdet
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
    rw [c3b_jt_congr jetCalc N hL_ev]
    exact c3b_jt_mat_mul_congr jetCalc N hAi0inv_an hAi0inv_an (c3b_analyticAt_matMul hAi0_an hChit_an)
      hJ0i_an (fun _ _ => rfl) (fun p q => (h0_eq p q).symm) a b
  intro a b
  rw [htr_at_t τ_src hτ_an hτ_mem a b]
  have hassoc : (fun ε => (A_iτ ε * (A_i0 ε)⁻¹ * J0_i ε) a b) = fun ε => (A_iτ ε * ((A_i0 ε)⁻¹ * J0_i ε)) a b :=
    funext fun ε => by simp [Matrix.mul_assoc]
  rw [hassoc]
  exact c3b_jt_mat_mul_congr jetCalc N hAiτ_an hAiτ_an hChit_an (c3b_analyticAt_matMul hAi0inv_an hJ0i_an)
    (fun _ _ => rfl) hChit_eq a b

private theorem c3b_overlap_hit_ev
    (flowReparam : T_4_2_flow_reparam)
    (trCocycle : T_4_2_tractor_transport_cocycle)
    {Λ : ℂ} {P : GenerationPresentation}
    {η ρ₀ R_hit T_hit δ_sm R_sm R_big : ℝ}
    {g_off : ℂ → MetricField} {F_hit : ℂ → Point → Matrix Index Index ℂ}
    {γ_hit : ℂ → Point → Point → ℂ → Point}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (hη : 0 < η) (hT_pos : 0 < T_hit) (hRlt : R_sm < R_big) (hR2 : R_big < 2)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε) ∧
      IsHitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart))
    {i j : K5Chart} {z zj0 : P9Pt}
    (hz_tube : z ∈ k5Tube δ_sm R_sm) (hzj_tube : zj0 ∈ k5Tube δ_sm R_sm)
    {w_i w_j w_p : ℂ → P9Pt} {y_p v_p u_p : ℂ → MPt} {u_j0 τ_phys s_p : ℂ → ℂ}
    (hy_p : ∀ ε, y_p ε = γ_hit ε (hitBase (P.physicalChart i) (w_i ε))
      (canonDir (F_hit ε) (P.physicalChart i) (w_i ε)) (τ_phys ε))
    (hv_p : ∀ ε, v_p ε = deriv (γ_hit ε (hitBase (P.physicalChart i) (w_i ε))
      (canonDir (F_hit ε) (P.physicalChart i) (w_i ε))) (τ_phys ε))
    (hu_p : ∀ ε, u_p ε = (F_hit ε (y_p ε))⁻¹.mulVec (v_p ε))
    (hs_p : ∀ ε, s_p ε = u_p ε (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2))
    (hw_p : ∀ ε, w_p ε = p59ChartToPhysical (P.physicalChart j) (y_p ε) (u_p ε))
    (hwi_an : ∀ q, AnalyticAt ℂ (fun ε => w_i ε q) 0)
    (hwi0 : w_i 0 = generationFlatToPhysical z) (hwj0 : w_j 0 = generationFlatToPhysical zj0)
    (hyi0_lt : ‖hitBase (P.physicalChart i) (w_i 0)‖ < R_hit)
    (hyj0_lt : ‖hitBase (P.physicalChart j) (w_j 0)‖ < R_hit)
    (hki0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (w_i 0)‖ < 5)
    (hkj0_lt : ‖canonDir (F_hit 0) (P.physicalChart j) (w_j 0)‖ < 5)
    (hki_pi : AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart i) (w_i ε)) 0)
    (huj0_an : AnalyticAt ℂ u_j0 0) (huj0_0 : u_j0 0 = 0)
    (hτp_an : AnalyticAt ℂ τ_phys 0) (hτp0_lt : ‖τ_phys 0‖ < T_hit)
    (hτp_eq : ∀ᶠ ε in 𝓝 (0 : ℂ), y_p ε (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2) = 0)
    (hyp_an : ∀ a, AnalyticAt ℂ (fun ε => y_p ε a) 0)
    (hyp0 : y_p 0 = hitBase (P.physicalChart j) (w_j 0))
    (hvp_an : ∀ a, AnalyticAt ℂ (fun ε => v_p ε a) 0)
    (hFp_an : ∀ a b, AnalyticAt ℂ (fun ε => F_hit ε (y_p ε) a b) 0)
    (hup_an : ∀ a, AnalyticAt ℂ (fun ε => u_p ε a) 0)
    (hsp0_ne : s_p 0 ≠ 0)
    (hwp0_eq : w_p 0 = w_j 0)
    (hspinv_vp0 : (s_p 0)⁻¹ • v_p 0 = canonDir (F_hit 0) (P.physicalChart j) (w_j 0)) :
    ∀ᶠ ε in 𝓝 (0 : ℂ),
      w_p ε = hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j (w_i ε) ∧
      τ_phys ε = hitTime (F_hit ε) (γ_hit ε) T_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart) i j (w_i ε) ∧
      hitBase (P.physicalChart j) (w_p ε) = y_p ε ∧
      v_p ε = s_p ε • canonDir (F_hit ε) (P.physicalChart j) (w_p ε) ∧
      γ_hit ε (y_p ε) ((s_p ε)⁻¹ • v_p ε) (u_j0 ε) =
        γ_hit ε (hitBase (P.physicalChart i) (w_i ε)) (canonDir (F_hit ε) (P.physicalChart i) (w_i ε)) (τ_phys ε + (s_p ε)⁻¹ * u_j0 ε) ∧
      A_tr ε (y_p ε) ((s_p ε)⁻¹ • v_p ε) (u_j0 ε) *
        A_tr ε (hitBase (P.physicalChart i) (w_i ε)) (canonDir (F_hit ε) (P.physicalChart i) (w_i ε)) (τ_phys ε) =
        A_tr ε (hitBase (P.physicalChart i) (w_i ε)) (canonDir (F_hit ε) (P.physicalChart i) (w_i ε)) (τ_phys ε + (s_p ε)⁻¹ * u_j0 ε) := by
  let c_i := P.physicalChart i; let c_j := P.physicalChart j
  let y_i : ℂ → MPt := fun ε => hitBase c_i (w_i ε)
  let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) c_i (w_i ε)
  let φ_phys : ℂ → P9Pt := fun ε => hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j (w_i ε)
  have hsp_an : AnalyticAt ℂ s_p 0 := (hup_an _).congr (Filter.Eventually.of_forall fun ε => (hs_p ε).symm)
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
    · exact (hup_an _).fun_div (hup_an _) (by rw [← hs_p 0]; exact hsp0_ne)
    · exact (hup_an _).fun_div (hup_an _) (by rw [← hs_p 0]; exact hsp0_ne)
  filter_upwards [Metric.ball_mem_nhds 0 hη, hτp_eq,
    (AnalyticMatrixInverse.analyticAt_det (fun ε => F_hit ε (y_p ε)) hFp_an).continuousAt.eventually_ne
      (by rw [hyp0, hF_hit_0 _ (c3b_mem_ball_zero.2 hyj0_lt), Matrix.det_one]; exact one_ne_zero),
    (AnalyticAt.pi hwi_an).continuousAt.eventually (c3b_canonChart_isOpen.mem_nhds hwi0_ch),
    hwp_an_pi.continuousAt.eventually (c3b_canonChart_isOpen.mem_nhds (by rw [hwp0_eq]; exact hwj0_ch)),
    hki_pi.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (c3b_mem_ball_zero.2 hki0_lt)),
    hτp_an.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (c3b_mem_ball_zero.2 hτp0_lt)),
    hsp_an.continuousAt.eventually_ne hsp0_ne,
    huj0_an.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by rw [huj0_0]; exact Metric.mem_ball_self hT_pos)),
    ((hsp_an.fun_inv hsp0_ne).continuousAt.smul (AnalyticAt.pi hvp_an).continuousAt).eventually
      ((Metric.isOpen_ball (x := (0 : Point)) (ε := 5)).mem_nhds
        (by change (s_p 0)⁻¹ • v_p 0 ∈ Metric.ball (0 : Point) 5; rw [hspinv_vp0]; exact c3b_mem_ball_zero.2 hkj0_lt)),
    (hτp_an.continuousAt.add ((hsp_an.fun_inv hsp0_ne).continuousAt.mul huj0_an.continuousAt)).eventually
      ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := T_hit)).mem_nhds
        (by change τ_phys 0 + (s_p 0)⁻¹ * u_j0 0 ∈ Metric.ball (0 : ℂ) T_hit; rw [huj0_0, mul_zero, add_zero]; exact c3b_mem_ball_zero.2 hτp0_lt))]
    with ε hε hBε hdetε hwiε hwpε hkiε hτpε hspne hujε hspvpε hsumε
  have hfl := (hHitFlow ε hε).1; have htr := (hHitFlow ε hε).2.1; have hht := (hHitFlow ε hε).2.2
  have hbase_eq : hitBase c_j (w_p ε) = y_p ε := by rw [hw_p ε]; exact c3b_hitBase_p59ChartToPhysical c_j (y_p ε) (u_p ε) hBε
  have hyp_lt : ‖y_p ε‖ < R_hit := by rw [← hbase_eq]; exact hwpε.1
  have horth_i := (hfl.2.2.2.2.2.1.2 (y_i ε) (c3b_mem_ball_zero.2 hwiε.1)).2.1
  have horth_p := (hfl.2.2.2.2.2.1.2 (y_p ε) (c3b_mem_ball_zero.2 hyp_lt)).2.1
  have hnull_p : metricPair (g_off ε (y_p ε)) (v_p ε) (v_p ε) = 0 := by
    rw [hy_p ε, hv_p ε]
    exact (hfl.2.2.2.2.2.2.2.2.2.2.2.1 (y_i ε) (k_i ε) (τ_phys ε) hwiε.1 (c3b_mem_ball_zero.1 hkiε)
      (c3b_mem_ball_zero.1 hτpε)).2.trans (c3b_canonDir_null horth_i rfl)
  have hu_null : metricPair FixedTangent.metric (u_p ε) (u_p ε) = 0 := by
    have hv : (F_hit ε (y_p ε)).mulVec (u_p ε) = v_p ε := by
      rw [hu_p ε, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetε), Matrix.one_mulVec]
    unfold metricPair; rw [← horth_p, ← c3b_metricPair_pullback_mat, hv]; exact hnull_p
  have hv_dir : v_p ε = s_p ε • canonDir (F_hit ε) c_j (w_p ε) := by
    have hv : (F_hit ε (y_p ε)).mulVec (u_p ε) = v_p ε := by
      rw [hu_p ε, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetε), Matrix.one_mulVec]
    have hhat_ne : u_p ε (p1Hat c_j.1, p1Hat c_j.2) ≠ 0 := by rw [← hs_p ε]; exact hspne
    conv_lhs => rw [← hv, c3b_null_vec_eq_smul_nullDir c_j (y_p ε) (u_p ε) hu_null hhat_ne, Matrix.mulVec_smul]
    simp only [canonDir, hbase_eq, hs_p ε]; rw [hw_p ε]
  have hcan : canonHitAt (F_hit ε) (γ_hit ε) T_hit (y_i ε) (k_i ε) c_j (w_p ε) (s_p ε) (τ_phys ε) :=
    ⟨c3b_mem_ball_zero.1 hτpε, by rw [← hy_p ε, hbase_eq], by rw [← hv_p ε]; exact hv_dir⟩
  obtain ⟨hφ_ch, s_tr, τ_tr, hcan_tr, huniq⟩ := hht i j (w_i ε) ⟨hwiε, w_p ε, hwpε, s_p ε, τ_phys ε, hcan⟩
  have hhitT_eq : τ_phys ε = hitTime (F_hit ε) (γ_hit ε) T_hit P.physicalChart
      (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart) i j (w_i ε) := by
    rcases Classical.epsilon_spec (⟨τ_tr, s_tr, hcan_tr⟩ : ∃ τ s, canonHitAt (F_hit ε) (γ_hit ε) T_hit (y_i ε) (k_i ε) c_j (φ_phys ε) s τ) with ⟨s_e, hcan_e⟩
    exact (huniq (w_p ε) (s_p ε) (τ_phys ε) hwpε hcan).2.trans (huniq (φ_phys ε) s_e _ hφ_ch hcan_e).2.symm
  have hrep := flowReparam (g_off ε) (γ_hit ε) ρ₀ R_hit 5 T_hit (fun y hy => ⟨(hfl.2.2.2.2.1 y hy).1, (hfl.2.2.2.2.1 y hy).2.2⟩)
    hfl.2.2.2.2.2.2.1 hfl.2.2.2.2.2.2.2.2.1 (y_i ε) (k_i ε) (τ_phys ε) (s_p ε)⁻¹ hwiε.1 (c3b_mem_ball_zero.1 hkiε) (c3b_mem_ball_zero.1 hτpε)
    (by rw [← hy_p ε]; exact hyp_lt) (by rw [← hv_p ε]; exact c3b_mem_ball_zero.1 hspvpε) (u_j0 ε) (c3b_mem_ball_zero.1 hujε) (c3b_mem_ball_zero.1 hsumε)
  have hcoc := trCocycle (ε * Λ) (g_off ε) (γ_hit ε) (A_tr ε) ρ₀ R_hit 5 T_hit hfl.2.2.2.2.1 hfl.2.2.2.2.2.2.1 htr hfl.2.2.2.2.2.2.2.2.1
    (y_i ε) (k_i ε) (τ_phys ε) (s_p ε)⁻¹ hwiε.1 (c3b_mem_ball_zero.1 hkiε) (c3b_mem_ball_zero.1 hτpε)
    (by rw [← hy_p ε]; exact hyp_lt) (by rw [← hv_p ε]; exact c3b_mem_ball_zero.1 hspvpε) (u_j0 ε) (c3b_mem_ball_zero.1 hujε) (c3b_mem_ball_zero.1 hsumε)
  refine ⟨(huniq (w_p ε) (s_p ε) (τ_phys ε) hwpε hcan).1, hhitT_eq, hbase_eq, hv_dir, ?_, ?_⟩
  · rw [hy_p ε, hv_p ε]; exact hrep.1
  · rw [hy_p ε, hv_p ε]; exact hcoc

private theorem c3b_overlap_hit_root
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compInv : T_6_2_compact_parameter_inverse)
    {N : ℕ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η R_hit T_hit : ℝ}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    (hP : IsGenerationPresentation P)
    (hMul : IsStrictSourceContactMultiplierV2 C R)
    (hη : 0 < η)
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hγ_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, ∀ v ∈ Metric.ball (0 : Point) 5,
      ∀ t ∈ Metric.ball (0 : ℂ) T_hit, γ_hit 0 x v t = x + t • v)
    {i j : K5Chart} {z : P9Pt} (hz : z ∈ C.overlap i j)
    {φz : ℂ → P9Pt} (hφ0 : φz 0 = k5Transition i j z)
    (hwi_an : ∀ q, AnalyticAt ℂ (fun ε => chartToPhysical ε i z q) 0)
    (hwi0 : chartToPhysical 0 i z = generationFlatToPhysical z)
    (hwj0 : chartToPhysical 0 j (φz 0) = generationFlatToPhysical (φz 0))
    (hyi0_lt : ‖hitBase (P.physicalChart i) (chartToPhysical 0 i z)‖ < R_hit)
    (hyj0_lt : ‖hitBase (P.physicalChart j) (chartToPhysical 0 j (φz 0))‖ < R_hit)
    (hki0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (chartToPhysical 0 i z)‖ < 5)
    {u_i1 : ℂ → ℂ} (hui1_0_lt : ‖u_i1 0‖ < T_hit)
    (hγi_0_eq_yj0 : γ_hit 0 (hitBase (P.physicalChart i) (chartToPhysical 0 i z))
      (canonDir (F_hit 0) (P.physicalChart i) (chartToPhysical 0 i z)) (u_i1 0) =
      hitBase (P.physicalChart j) (chartToPhysical 0 j (φz 0))) :
    let c_i := P.physicalChart i; let c_j := P.physicalChart j
    let y_i : ℂ → MPt := fun ε => hitBase c_i (chartToPhysical ε i z)
    let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) c_i (chartToPhysical ε i z)
    ∃ τ_phys : ℂ → ℂ,
      let y_p : ℂ → MPt := fun ε => γ_hit ε (y_i ε) (k_i ε) (τ_phys ε)
      let v_p : ℂ → MPt := fun ε => deriv (γ_hit ε (y_i ε) (k_i ε)) (τ_phys ε)
      let u_p : ℂ → MPt := fun ε => (F_hit ε (y_p ε))⁻¹.mulVec (v_p ε)
      let s_p : ℂ → ℂ := fun ε => u_p ε (p1Hat c_j.1, p1Hat c_j.2)
      AnalyticAt ℂ τ_phys 0 ∧ τ_phys 0 = u_i1 0 ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), y_p ε (p1Hat c_j.1, p1Hat c_j.2) = 0) ∧
      (∀ a, AnalyticAt ℂ (fun ε => y_p ε a) 0) ∧ y_p 0 = hitBase c_j (chartToPhysical 0 j (φz 0)) ∧
      (∀ a, AnalyticAt ℂ (fun ε => v_p ε a) 0) ∧
      (∀ a b, AnalyticAt ℂ (fun ε => F_hit ε (y_p ε) a b) 0) ∧
      (∀ a, AnalyticAt ℂ (fun ε => u_p ε a) 0) ∧
      AnalyticAt ℂ s_p 0 ∧ s_p 0 ≠ 0 ∧
      p59ChartToPhysical c_j (y_p 0) (u_p 0) = chartToPhysical 0 j (φz 0) ∧
      (s_p 0)⁻¹ • v_p 0 = canonDir (F_hit 0) c_j (chartToPhysical 0 j (φz 0)) := by
  intro c_i c_j y_i k_i
  have hyi_pi : AnalyticAt ℂ y_i 0 := AnalyticAt.pi (c3b_analyticAt_hitBase (c := c_i) hwi_an)
  have hki_pi : AnalyticAt ℂ k_i 0 := AnalyticAt.pi (c3b_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hwi_an hyi0_lt)
  let B_hit : ℂ × ℂ → ℂ := fun p => γ_hit p.1 (y_i p.1) (k_i p.1) p.2 (p1Hat c_j.1, p1Hat c_j.2)
  have hB_an : AnalyticAt ℂ B_hit (0, u_i1 0) :=
    (c3b_proj_an (p1Hat c_j.1, p1Hat c_j.2)).comp
      (c3b_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl (c3b_fst_comp hyi_pi) hyi0_lt (c3b_fst_comp hki_pi) hki0_lt analyticAt_snd hui1_0_lt)
  have hki0_eq : k_i 0 = nullDir c_i (-z 2, -z 4) := by
    dsimp only [k_i, canonDir, c_i]
    rw [hF_hit_0 _ (c3b_mem_ball_zero.2 hyi0_lt), Matrix.one_mulVec, hwi0]; rfl
  have hki0_hat_ne : k_i 0 (p1Hat c_j.1, p1Hat c_j.2) ≠ 0 := by
    have hov := hMul.2.1 i j hz; rw [hki0_eq]; dsimp only [c_i, c_j]; rw [hP.2.2.2.1 i, hP.2.2.2.1 j]
    exact c3b_nullDir_hat_ne i j z hov
  have hB_der : deriv (fun τ => B_hit (0, τ)) (u_i1 0) ≠ 0 := by
    have hγ0_ev : (fun τ => B_hit (0, τ)) =ᶠ[𝓝 (u_i1 0)] fun τ => y_i 0 (p1Hat c_j.1, p1Hat c_j.2) + τ * k_i 0 (p1Hat c_j.1, p1Hat c_j.2) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (c3b_mem_ball_zero.2 hui1_0_lt)) fun τ hτ => by
        simp [B_hit, hγ_hit_0 (y_i 0) (c3b_mem_ball_zero.2 hyi0_lt) (k_i 0) (c3b_mem_ball_zero.2 hki0_lt) τ hτ]
    have hd : HasDerivAt (fun τ : ℂ => y_i 0 (p1Hat c_j.1, p1Hat c_j.2) + τ * k_i 0 (p1Hat c_j.1, p1Hat c_j.2))
        (k_i 0 (p1Hat c_j.1, p1Hat c_j.2)) (u_i1 0) := by
      simpa using ((hasDerivAt_id (u_i1 0)).mul_const (k_i 0 (p1Hat c_j.1, p1Hat c_j.2))).const_add
        (y_i 0 (p1Hat c_j.1, p1Hat c_j.2))
    rw [(hd.congr_of_eventuallyEq hγ0_ev).deriv]; exact hki0_hat_ne
  have hB0_zero : B_hit (0, u_i1 0) = 0 := by
    dsimp only [B_hit, y_i, k_i, c_i]; rw [hγi_0_eq_yj0]; simp [c_j, hitBase]
  obtain ⟨τ_phys, hτp_an, hτp0, hτp_eq⟩ := c3b_analyticAt_1d_root compInv hB_an hB0_zero hB_der
  refine ⟨τ_phys, ?_⟩
  let y_p : ℂ → MPt := fun ε => γ_hit ε (y_i ε) (k_i ε) (τ_phys ε)
  let v_p : ℂ → MPt := fun ε => deriv (γ_hit ε (y_i ε) (k_i ε)) (τ_phys ε)
  let u_p : ℂ → MPt := fun ε => (F_hit ε (y_p ε))⁻¹.mulVec (v_p ε)
  let s_p : ℂ → ℂ := fun ε => u_p ε (p1Hat c_j.1, p1Hat c_j.2)
  have hyp_pi : AnalyticAt ℂ y_p 0 :=
    c3b_analyticAt_γ_comp hγ_hit_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hτp_an (by rw [hτp0]; exact hui1_0_lt)
  have hyp_an : ∀ a, AnalyticAt ℂ (fun ε => y_p ε a) 0 := fun a => (c3b_proj_an a).comp hyp_pi
  have hyp0 : y_p 0 = hitBase c_j (chartToPhysical 0 j (φz 0)) := by dsimp only [y_p, y_i, k_i, c_i]; rw [hτp0, hγi_0_eq_yj0]
  have hvp_an : ∀ a, AnalyticAt ℂ (fun ε => v_p ε a) 0 :=
    c3b_analyticAt_deriv_γ_comp jetCalc hγ_hit_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hτp_an (by rw [hτp0]; exact hui1_0_lt)
  have hvp0 : v_p 0 = k_i 0 := by
    have hev : γ_hit 0 (y_i 0) (k_i 0) =ᶠ[𝓝 (u_i1 0)] fun t => y_i 0 + t • k_i 0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (c3b_mem_ball_zero.2 hui1_0_lt))
        fun t ht => hγ_hit_0 (y_i 0) (c3b_mem_ball_zero.2 hyi0_lt) (k_i 0) (c3b_mem_ball_zero.2 hki0_lt) t ht
    simpa [v_p, hτp0] using (((hasDerivAt_id (u_i1 0)).smul_const (k_i 0)).const_add (y_i 0) |>.congr_of_eventuallyEq hev).deriv
  have hFp_an : ∀ a b, AnalyticAt ℂ (fun ε => F_hit ε (y_p ε) a b) 0 :=
    c3b_analyticAt_Fhit_comp hF_hit_an hη analyticAt_id rfl hyp_pi (by rw [hyp0]; exact hyj0_lt)
  have hFpinv_an := AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => F_hit ε (y_p ε)) hFp_an
    (by rw [hyp0, hF_hit_0 _ (c3b_mem_ball_zero.2 hyj0_lt), Matrix.det_one]; exact one_ne_zero)
  have hup_an : ∀ a, AnalyticAt ℂ (fun ε => u_p ε a) 0 := c3b_analyticAt_mulVec hFpinv_an hvp_an
  have hup0 : u_p 0 = k_i 0 := by
    dsimp only [u_p]; rw [hyp0, hF_hit_0 _ (c3b_mem_ball_zero.2 hyj0_lt), inv_one, Matrix.one_mulVec, hvp0]
  have hsp_an : AnalyticAt ℂ s_p 0 := hup_an _
  have hsp0_ne : s_p 0 ≠ 0 := by simp only [s_p, hup0]; exact hki0_hat_ne
  have hdir0_rel : u_p 0 = s_p 0 • nullDir c_j (hitDir (chartToPhysical 0 j (φz 0))) := by
    have hov := hMul.2.1 i j hz
    have hwj0_eq : hitDir (chartToPhysical 0 j (φz 0)) = (-(k5Transition i j z) 2, -(k5Transition i j z) 4) := by
      rw [hwj0, hφ0]; simp [hitDir, generationFlatToPhysical]
    dsimp only [s_p]; rw [hup0, hki0_eq, hwj0_eq]; dsimp only [c_i, c_j]; rw [hP.2.2.2.1 i, hP.2.2.2.1 j]
    exact c3b_nullDir_transition i j z hov
  have hwp0_eq_wj0 : p59ChartToPhysical c_j (y_p 0) (u_p 0) = chartToPhysical 0 j (φz 0) := by
    rw [hyp0, hdir0_rel]; exact c3b_p59ChartToPhysical_smul_canonDir c_j (chartToPhysical 0 j (φz 0)) hsp0_ne
  have hspinv_vp0 : (s_p 0)⁻¹ • v_p 0 = canonDir (F_hit 0) c_j (chartToPhysical 0 j (φz 0)) := by
    have h1 : (s_p 0)⁻¹ • u_p 0 = nullDir c_j (hitDir (chartToPhysical 0 j (φz 0))) := by
      rw [hdir0_rel, smul_smul, inv_mul_cancel₀ hsp0_ne, one_smul]
    rw [hvp0, ← hup0, h1]; dsimp only [canonDir]; rw [hF_hit_0 _ (c3b_mem_ball_zero.2 hyj0_lt), Matrix.one_mulVec]
  exact ⟨hτp_an, hτp0, hτp_eq, hyp_an, hyp0, hvp_an, hFp_an, hup_an, hsp_an, hsp0_ne, hwp0_eq_wj0, hspinv_vp0⟩

private theorem c3b_overlap_hit_jets
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {η R_hit : ℝ} {c_j : Bool × Bool}
    {F_hit : ℂ → Point → Matrix Index Index ℂ}
    (hη : 0 < η)
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    {w_j w_p w_hit : ℂ → P9Pt} {y_p v_p u_p : ℂ → MPt} {s_p : ℂ → ℂ}
    (hw_p : ∀ ε, w_p ε = p59ChartToPhysical c_j (y_p ε) (u_p ε))
    (hs_p : ∀ ε, s_p ε = u_p ε (p1Hat c_j.1, p1Hat c_j.2))
    (hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0)
    (hyp_an : ∀ a, AnalyticAt ℂ (fun ε => y_p ε a) 0)
    (hup_an : ∀ a, AnalyticAt ℂ (fun ε => u_p ε a) 0)
    (hsp_an : AnalyticAt ℂ s_p 0) (hsp0_ne : s_p 0 ≠ 0)
    (hyj0_lt : ‖hitBase c_j (w_j 0)‖ < R_hit)
    (hOv_phys : ∀ q : Fin 5, jetTrunc N (fun ε => w_j ε q) = jetTrunc N (fun ε => w_hit ε q))
    (hhit_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      w_p ε = w_hit ε ∧ hitBase c_j (w_p ε) = y_p ε ∧ v_p ε = s_p ε • canonDir (F_hit ε) c_j (w_p ε)) :
    (∀ a : Index, jetTrunc N (fun ε => hitBase c_j (w_j ε) a) = jetTrunc N (fun ε => y_p ε a)) ∧
    (∀ a : Index, jetTrunc N (fun ε => canonDir (F_hit ε) c_j (w_j ε) a) =
      jetTrunc N (fun ε => ((s_p ε)⁻¹ • v_p ε) a)) := by
  have hwj_eq_wp : ∀ q : Fin 5, jetTrunc N (fun ε => w_j ε q) = jetTrunc N (fun ε => w_p ε q) := fun q =>
    (hOv_phys q).trans (c3b_jt_congr jetCalc N (hhit_ev.mono fun ε hε => (congrFun hε.1 q).symm))
  have hwp_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => w_p ε q) 0 := fun q => by
    have hq : (fun ε => w_p ε q) = fun ε => p59ChartToPhysical c_j (y_p ε) (u_p ε) q := funext fun ε => congrFun (hw_p ε) q
    rw [hq]; fin_cases q
    · exact hyp_an _
    · exact hyp_an _
    · exact hyp_an _
    · exact (hup_an _).fun_div (hup_an _) (by rw [← hs_p 0]; exact hsp0_ne)
    · exact (hup_an _).fun_div (hup_an _) (by rw [← hs_p 0]; exact hsp0_ne)
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [← c3b_jt_congr jetCalc N (hhit_ev.mono fun ε hε => congrFun hε.2.1 a)]
    unfold hitBase; split_ifs; exact rfl; exact hwj_eq_wp 0; exact hwj_eq_wp 1; exact hwj_eq_wp 2
  · have hsp_ev : (fun ε => ((s_p ε)⁻¹ • v_p ε) a) =ᶠ[𝓝 (0 : ℂ)] fun ε => canonDir (F_hit ε) c_j (w_p ε) a := by
      filter_upwards [hhit_ev, hsp_an.continuousAt.eventually_ne hsp0_ne] with ε hε hspne
      rw [hε.2.2, smul_smul, inv_mul_cancel₀ hspne, one_smul]
    rw [c3b_jt_congr jetCalc N hsp_ev]
    have hcd_an : AnalyticAt ℂ (fun p : ℂ × P9Pt => canonDir (F_hit p.1) c_j p.2 a) ((0 : ℂ), w_j 0) :=
      c3b_analyticAt_canonDir (E := ℂ × P9Pt) (e := Prod.fst) (w := Prod.snd) (p₀ := ((0 : ℂ), w_j 0))
        hF_hit_an hη analyticAt_fst rfl (fun q => c3b_proj_comp q (analyticAt_snd (p := ((0 : ℂ), w_j 0)))) hyj0_lt a
    exact c3b_comp_congr compCong N (fun p : ℂ × P9Pt => canonDir (F_hit p.1) c_j p.2 a) w_j w_p (w_j 0) rfl
      hwj_an hwp_an hcd_an hwj_eq_wp

private theorem c3b_overlap_time_match
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hC : IsFiniteContactStage C) (hAn : IsAnalyticSourceReadout C R) (hSel : IsStrictSourceSelectedTractorV2 Λ C R)
    (hη : 0 < η) (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray) (hT_pos : 0 < T_hit)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hR2 : R_big < 2)
    (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hRayDom : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z)
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hγ_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, ∀ v ∈ Metric.ball (0 : Point) 5,
      ∀ t ∈ Metric.ball (0 : ℂ) T_hit, γ_hit 0 x v t = x + t • v)
    (hHitFlow0 : IsHitFlowData (g_off 0) (F_hit 0) (γ_hit 0) ρ₀ R_hit 5 T_hit)
    (hFields : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineSlope v.1 i v.2) (0, w) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineOrigin v.1 i v.2) (0, w) ∧
      physicalHitTime 0 i w = 0 ∧ chartToPhysical 0 i w = generationFlatToPhysical w ∧
      affineOrigin 0 i w = 0)
    (hSingle : ∀ i, ∀ z ∈ C.chart i,
      jetTrunc N (fun ε => affineOrigin ε i z) = jetTrunc N (fun ε =>
        -sourceReadoutAffineOffset R ε i z (physicalHitTime ε i z) * affineSlope ε i z) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
        s 0 t ∈ Metric.ball (0 : ℂ) T_hit ∧ AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
            jetTrunc N (fun ε => γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
              (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z)) (s ε t) a))
    {i j : K5Chart} {z : P9Pt} (hzi : z ∈ C.chart i)
    {φz : ℂ → P9Pt} (hφz_an : ∀ q, AnalyticAt ℂ (fun ε => φz ε q) 0)
    (hzj_ch : φz 0 ∈ C.chart j) (hzj_tube : φz 0 ∈ k5Tube δ_sm R_sm) (hzj_big : φz 0 ∈ k5Tube δ_big R_big)
    {τ_src : ℂ → ℂ} (hτ_an : AnalyticAt ℂ τ_src 0) (hτ_mem : τ_src 0 ∈ Metric.ball (0 : ℂ) ρ_ray)
    (hray_τ_in : R.lift.rayPoint 0 i z (τ_src 0) ∈ Metric.ball (0 : MPt) ρ₀)
    (hx_match : ∀ b : Index, jetTrunc N (fun ε => R.lift.rayPoint ε i z (τ_src ε) b) =
      jetTrunc N (fun ε => R.lift.rayPoint ε j (φz ε) 0 b))
    (hxiτ_an : ∀ c, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (τ_src ε) c) 0)
    (hxj0_an : ∀ c, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε j (φz ε) 0 c) 0)
    (hyi_an : ∀ a, AnalyticAt ℂ (fun ε => hitBase (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hki_an : ∀ a, AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z) a) 0)
    (hyj_an : ∀ a, AnalyticAt ℂ (fun ε => hitBase (P.physicalChart j) (chartToPhysical ε j (φz ε)) a) 0)
    (hkj_an : ∀ a, AnalyticAt ℂ (fun ε => canonDir (F_hit ε) (P.physicalChart j) (chartToPhysical ε j (φz ε)) a) 0)
    (hyj0 : hitBase (P.physicalChart j) (chartToPhysical 0 j (φz 0)) = ft2RayBase j (φz 0))
    (hyi0_lt : ‖hitBase (P.physicalChart i) (chartToPhysical 0 i z)‖ < R_hit)
    (hki0_lt : ‖canonDir (F_hit 0) (P.physicalChart i) (chartToPhysical 0 i z)‖ < 5)
    (hyj0_lt : ‖hitBase (P.physicalChart j) (chartToPhysical 0 j (φz 0))‖ < R_hit)
    (hkj0_lt : ‖canonDir (F_hit 0) (P.physicalChart j) (chartToPhysical 0 j (φz 0))‖ < 5)
    {τ_phys s_p : ℂ → ℂ} {y_p v_p : ℂ → MPt}
    (hτp_an : AnalyticAt ℂ τ_phys 0) (hτp0 : τ_phys 0 = p59PhysicalAffineParam R affineSlope physicalHitTime 0 i z (τ_src 0))
    (hyp_an : ∀ a, AnalyticAt ℂ (fun ε => y_p ε a) 0) (hvp_an : ∀ a, AnalyticAt ℂ (fun ε => v_p ε a) 0)
    (hsp_an : AnalyticAt ℂ s_p 0) (hsp0_ne : s_p 0 ≠ 0)
    (huj0_an : AnalyticAt ℂ (fun ε => affineOrigin ε j (φz ε)) 0) (huj0_0 : affineOrigin 0 j (φz 0) = 0)
    (hrep_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      γ_hit ε (y_p ε) ((s_p ε)⁻¹ • v_p ε) (affineOrigin ε j (φz ε)) =
        γ_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i z))
          (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i z))
          (τ_phys ε + (s_p ε)⁻¹ * affineOrigin ε j (φz ε)))
    (hyj_eq_yp : ∀ a : Index, jetTrunc N (fun ε => hitBase (P.physicalChart j) (chartToPhysical ε j (φz ε)) a) =
      jetTrunc N (fun ε => y_p ε a))
    (hkj_eq_spvp : ∀ a : Index, jetTrunc N (fun ε => canonDir (F_hit ε) (P.physicalChart j) (chartToPhysical ε j (φz ε)) a) =
      jetTrunc N (fun ε => ((s_p ε)⁻¹ • v_p ε) a)) :
    jetTrunc N (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z (τ_src ε)) =
      jetTrunc N (fun ε => τ_phys ε + (s_p ε)⁻¹ * affineOrigin ε j (φz ε)) := by
  let c_i := P.physicalChart i; let c_j := P.physicalChart j
  let y_i : ℂ → MPt := fun ε => hitBase c_i (chartToPhysical ε i z)
  let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) c_i (chartToPhysical ε i z)
  let y_j : ℂ → MPt := fun ε => hitBase c_j (chartToPhysical ε j (φz ε))
  let k_j : ℂ → MPt := fun ε => canonDir (F_hit ε) c_j (chartToPhysical ε j (φz ε))
  let u_i1 : ℂ → ℂ := fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z (τ_src ε)
  let u_j0 : ℂ → ℂ := fun ε => affineOrigin ε j (φz ε)
  have hui1_an := c3b_slice_curve ((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.1 hτ_an
  have hui1_0_lt : ‖u_i1 0‖ < T_hit := c3b_mem_ball_zero.1 ((hSingle i z hzi).2 (τ_src 0) hτ_mem).1
  have hyi_pi : AnalyticAt ℂ y_i 0 := AnalyticAt.pi hyi_an
  have hki_pi : AnalyticAt ℂ k_i 0 := AnalyticAt.pi hki_an
  let a0 : Index := (p1Hat c_i.1, p1Hat c_i.2)
  let Bi : ℂ × ℂ → ℂ := fun p => γ_hit p.1 (y_i p.1) (k_i p.1) p.2 a0
  have hBi_an : AnalyticAt ℂ Bi (0, u_i1 0) :=
    (c3b_proj_an a0).comp (c3b_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl
      (c3b_fst_comp hyi_pi) hyi0_lt (c3b_fst_comp hki_pi) hki0_lt analyticAt_snd hui1_0_lt)
  have hBi_der : deriv (fun τ => Bi (0, τ)) (u_i1 0) ≠ 0 := by
    have hev : (fun τ => Bi (0, τ)) =ᶠ[𝓝 (u_i1 0)] fun τ => y_i 0 a0 + τ * k_i 0 a0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (c3b_mem_ball_zero.2 hui1_0_lt)) fun τ hτ => by
        simp [Bi, hγ_hit_0 (y_i 0) (c3b_mem_ball_zero.2 hyi0_lt) (k_i 0) (c3b_mem_ball_zero.2 hki0_lt) τ hτ]
    rw [(((hasDerivAt_id (u_i1 0)).mul_const (k_i 0 a0)).const_add _ |>.congr_of_eventuallyEq hev).deriv]
    dsimp only [a0, k_i, canonDir, c_i]
    rw [hF_hit_0 _ (c3b_mem_ball_zero.2 hyi0_lt)]
    simp [Matrix.one_mulVec, nullDir, p1Spinor]
  refine c3b_jt_root_unique jetCalc compInv compCong hBi_an hui1_an (hτp_an.fun_add ((hsp_an.fun_inv hsp0_ne).fun_mul huj0_an))
    (by simp [hτp0, huj0_0]) hBi_der ?_
  have hpos_i : jetTrunc N (fun ε => γ_hit ε (y_i ε) (k_i ε) (u_i1 ε) a0) = jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z (τ_src ε)) a0) := by
    have hL_an : AnalyticAt ℂ (fun p : ℂ × ℂ => toNormal p.1 (R.lift.rayPoint p.1 i z p.2) a0) (0, τ_src 0) :=
      (c3b_proj_an a0).comp (c3b_analyticAt_toNormal_comp htoNormal_an hη analyticAt_fst rfl
        (AnalyticAt.pi (hAn.2.2.2.1 i z (Or.inl hzi) (τ_src 0) (hRayDom i z hzi hτ_mem)).1) hray_τ_in)
    have hR_an : AnalyticAt ℂ (fun p : ℂ × ℂ => γ_hit p.1 (y_i p.1) (k_i p.1) (p59PhysicalAffineParam R affineSlope physicalHitTime p.1 i z p.2) a0) (0, τ_src 0) :=
      (c3b_proj_an a0).comp (c3b_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl
        (c3b_fst_comp hyi_pi) hyi0_lt (c3b_fst_comp hki_pi) hki0_lt ((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.1 hui1_0_lt)
    exact (c3b_jt_comp_eq_1d jetCalc N
      (fun p => toNormal p.1 (R.lift.rayPoint p.1 i z p.2) a0)
      (fun p => γ_hit p.1 (y_i p.1) (k_i p.1) (p59PhysicalAffineParam R affineSlope physicalHitTime p.1 i z p.2) a0)
      τ_src (τ_src 0) rfl hL_an hR_an hτ_an
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hτ_mem) fun t ht => ((hSingle i z hzi).2 t ht).2.2 a0)).symm
  have hpos_ij : jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z (τ_src ε)) a0) = jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε j (φz ε) 0) a0) :=
    c3b_comp_congr compCong N (fun p : ℂ × MPt => toNormal p.1 p.2 a0)
      (fun ε => R.lift.rayPoint ε i z (τ_src ε)) (fun ε => R.lift.rayPoint ε j (φz ε) 0)
      (R.lift.rayPoint 0 i z (τ_src 0)) rfl
      hxiτ_an hxj0_an
      (c3b_proj_comp a0 (htoNormal_an (0, R.lift.rayPoint 0 i z (τ_src 0)) ⟨Metric.mem_ball_self hη, hray_τ_in⟩))
      hx_match
  have hpos_j : jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε j (φz ε) 0) a0) = jetTrunc N (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε) a0) := by
    have hFj := hFields j (φz 0) hzj_tube
    have hy_w : AnalyticAt ℂ (fun p : ℂ × P9Pt => hitBase c_j (chartToPhysical p.1 j p.2)) (0, φz 0) :=
      AnalyticAt.pi (c3b_analyticAt_hitBase (c := c_j) hFj.2.1)
    have hk_w : AnalyticAt ℂ (fun p : ℂ × P9Pt => canonDir (F_hit p.1) c_j (chartToPhysical p.1 j p.2)) (0, φz 0) :=
      AnalyticAt.pi (c3b_analyticAt_canonDir hF_hit_an hη analyticAt_fst rfl hFj.2.1 hyj0_lt)
    have hL_j : AnalyticAt ℂ (fun p : ℂ × P9Pt => toNormal p.1 (R.lift.rayPoint p.1 j p.2 0) a0) (0, φz 0) :=
      (c3b_proj_an a0).comp (c3b_analyticAt_toNormal_comp htoNormal_an hη analyticAt_fst rfl
        (AnalyticAt.pi fun b => c3b_comp ((hBig j (φz 0) hzj_big).1 b) (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl)
        (by rw [(hBig j (φz 0) hzj_big).2.1, ← hyj0]; exact Metric.ball_subset_ball hRρ.le (c3b_mem_ball_zero.2 hyj0_lt)))
    have hR_j : AnalyticAt ℂ (fun p : ℂ × P9Pt => γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j p.2)) (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j p.2)) (affineOrigin p.1 j p.2) a0) (0, φz 0) :=
      (c3b_proj_an a0).comp (c3b_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl hy_w hyj0_lt hk_w hkj0_lt hFj.2.2.2.1 (by simpa [u_j0, huj0_0] using hT_pos))
    refine c3b_jt_comp_eq_vec jetCalc N
      (fun p => toNormal p.1 (R.lift.rayPoint p.1 j p.2 0) a0)
      (fun p => γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j p.2)) (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j p.2)) (affineOrigin p.1 j p.2) a0)
      φz (φz 0) rfl hL_j hR_j hφz_an ?_
    have hChj_open : IsOpen (C.chart j) := by rw [← (hC.2.2.1 j).1]; exact (hC.2.1 j j).1
    filter_upwards [hChj_open.mem_nhds hzj_ch] with w hw
    have hw_tube := hChart j hw; have hFw := hFields j w hw_tube
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ_ray := Metric.mem_ball_self hρray
    have htrw := hSel.1.1 j w hw; have h0d := htrw.2.2.2.2.2.2.2.2.2 0 htrw.2.2.1
    have hoff_an : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceReadoutAffineOffset R p.1 j w p.2) (0, 0) :=
      (h0d.2.1 0 1).fun_div ((c3b_comp h0d.1 (analyticAt_fst.prod analyticAt_const) rfl).fun_mul h0d.1) (mul_ne_zero h0d.2.2.1 h0d.2.2.1)
    have hoffh_an := c3b_slice_curve hoff_an (c3b_slice_eps hFw.1) hFw.2.2.2.2.1
    have hs0_w : jetTrunc N (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε j w 0) = jetTrunc N (fun ε => affineOrigin ε j w) := by
      rw [(hSingle j w hw).1]; unfold p59PhysicalAffineParam
      rw [c3b_jt_mul jetCalc N (c3b_slice_eps hFw.2.2.1) ((c3b_slice_eps hoff_an).fun_sub hoffh_an),
        c3b_jt_sub jetCalc N (c3b_slice_eps hoff_an) hoffh_an, htrw.2.2.2.1, zero_sub,
        c3b_jt_mul jetCalc N hoffh_an.fun_neg (c3b_slice_eps hFw.2.2.1), c3b_jt_neg jetCalc N hoffh_an]; ring
    have hyw0_lt : ‖hitBase c_j (chartToPhysical 0 j w)‖ < R_hit := by
      have : hitBase c_j (chartToPhysical 0 j w) = ft2RayBase j w := by simp [hFw.2.2.2.2.2.1, c_j, hP.2.2.2.1 j, ← c3b_ft2RayBase_eq_hitBase]
      rw [this]; exact (hBig j w (c3b_closure_k5Tube_subset hδlt hRlt (subset_closure hw_tube))).2.2
    have hkw0_lt : ‖canonDir (F_hit 0) c_j (chartToPhysical 0 j w)‖ < 5 := by
      have : canonDir (F_hit 0) c_j (chartToPhysical 0 j w) = (F_hit 0 (hitBase c_j (chartToPhysical 0 j w))).mulVec (nullDir c_j (-w 2, -w 4)) := by
        simp [canonDir, hFw.2.2.2.2.2.1, hitDir, generationFlatToPhysical]
      rw [this]; exact hHitFlow0.2.2.2.2.2.2.2.1 c_j _ (-w 2, -w 4) hyw0_lt
        (by simpa using hw_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hw_tube.2.2.2.2.trans (hRlt.trans hR2))
    rw [((hSingle j w hw).2 0 h0mem).2.2 a0]
    exact c3b_comp_congr_1 compCong N
      (fun p : ℂ × ℂ => γ_hit p.1 (hitBase c_j (chartToPhysical p.1 j w)) (canonDir (F_hit p.1) c_j (chartToPhysical p.1 j w)) p.2 a0)
      (fun ε => p59PhysicalAffineParam R affineSlope physicalHitTime ε j w 0) (fun ε => affineOrigin ε j w)
      (p59PhysicalAffineParam R affineSlope physicalHitTime 0 j w 0) rfl
      (c3b_slice_eps ((hSingle j w hw).2 0 h0mem).2.1) (c3b_slice_eps hFw.2.2.2.1)
      (c3b_proj_comp a0 (c3b_analyticAt_γ_comp hγ_hit_an hη analyticAt_fst rfl
        (c3b_fst_comp (AnalyticAt.pi (c3b_analyticAt_hitBase (c := c_j) fun q => c3b_slice_eps (hFw.2.1 q)))) hyw0_lt
        (c3b_fst_comp (AnalyticAt.pi (c3b_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl (fun q => c3b_slice_eps (hFw.2.1 q)) hyw0_lt))) hkw0_lt
        analyticAt_snd (c3b_mem_ball_zero.1 ((hSingle j w hw).2 0 h0mem).1)))
      hs0_w
  have hpos_jp : jetTrunc N (fun ε => γ_hit ε (y_j ε) (k_j ε) (u_j0 ε) a0) = jetTrunc N (fun ε => γ_hit ε (y_p ε) ((s_p ε)⁻¹ • v_p ε) (u_j0 ε) a0) :=
    c3b_comp_congr_2 compCong N
      (fun p : ℂ × Point × Point => γ_hit p.1 p.2.1 p.2.2 (u_j0 p.1) a0)
      y_j y_p k_j (fun ε => (s_p ε)⁻¹ • v_p ε) (y_j 0) (k_j 0) rfl rfl
      hyj_an hyp_an hkj_an (fun a => (hsp_an.fun_inv hsp0_ne).fun_mul (hvp_an a))
      (c3b_proj_comp a0 (c3b_analyticAt_γ_comp hγ_hit_an hη (analyticAt_fst (p := ((0 : ℂ), (y_j 0, k_j 0)))) rfl
        (c3b_snd_fst _) hyj0_lt
        (c3b_snd_snd _) hkj0_lt
        (c3b_fst_comp huj0_an) (by simpa [u_j0, huj0_0] using hT_pos)))
      hyj_eq_yp hkj_eq_spvp
  exact hpos_i.trans (hpos_ij.trans (hpos_j.trans (hpos_jp.trans (c3b_jt_congr jetCalc N (hrep_ev.mono fun ε hε => congrFun hε a0)))))

private theorem c3b_overlap_bundle_cocycle
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {η R_hit T_hit : ℝ}
    {F_hit : ℂ → Point → Matrix Index Index ℂ}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (hη : 0 < η) (hT_pos : 0 < T_hit)
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hA_tr_an : ∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    {y_i k_i y_j k_j y_p v_p : ℂ → MPt} {u_i1 u_j0 τ_phys s_p : ℂ → ℂ}
    (hyi_an : ∀ a, AnalyticAt ℂ (fun ε => y_i ε a) 0) (hki_an : ∀ a, AnalyticAt ℂ (fun ε => k_i ε a) 0)
    (hyj_an : ∀ a, AnalyticAt ℂ (fun ε => y_j ε a) 0) (hkj_an : ∀ a, AnalyticAt ℂ (fun ε => k_j ε a) 0)
    (hyp_an : ∀ a, AnalyticAt ℂ (fun ε => y_p ε a) 0) (hvp_an : ∀ a, AnalyticAt ℂ (fun ε => v_p ε a) 0)
    (hui1_an : AnalyticAt ℂ u_i1 0) (huj0_an : AnalyticAt ℂ u_j0 0)
    (hτp_an : AnalyticAt ℂ τ_phys 0) (hsp_an : AnalyticAt ℂ s_p 0)
    (hyi0_lt : ‖y_i 0‖ < R_hit) (hki0_lt : ‖k_i 0‖ < 5) (hui1_0_lt : ‖u_i1 0‖ < T_hit)
    (hyj0_lt : ‖y_j 0‖ < R_hit) (hkj0_lt : ‖k_j 0‖ < 5) (huj0_0 : u_j0 0 = 0)
    (hτp0 : τ_phys 0 = u_i1 0) (hyp0 : y_p 0 = y_j 0) (hsp0_ne : s_p 0 ≠ 0)
    (hspinv_vp0 : (s_p 0)⁻¹ • v_p 0 = k_j 0)
    (hAj0_0 : A_tr 0 (y_j 0) (k_j 0) (u_j0 0) = 1)
    (hcoc_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
      A_tr ε (y_p ε) ((s_p ε)⁻¹ • v_p ε) (u_j0 ε) * A_tr ε (y_i ε) (k_i ε) (τ_phys ε) =
        A_tr ε (y_i ε) (k_i ε) (τ_phys ε + (s_p ε)⁻¹ * u_j0 ε))
    (hyj_eq_yp : ∀ a : Index, jetTrunc N (fun ε => y_j ε a) = jetTrunc N (fun ε => y_p ε a))
    (hkj_eq_spvp : ∀ a : Index, jetTrunc N (fun ε => k_j ε a) = jetTrunc N (fun ε => ((s_p ε)⁻¹ • v_p ε) a))
    (hui1_eq_sum : jetTrunc N u_i1 = jetTrunc N (fun ε => τ_phys ε + (s_p ε)⁻¹ * u_j0 ε)) :
    (∀ a b, AnalyticAt ℂ (fun ε => A_tr ε (y_i ε) (k_i ε) (τ_phys ε) a b) 0) ∧
    (∀ a b, AnalyticAt ℂ (fun ε => (trFrameMat (F_hit ε (y_p ε)))⁻¹ a b) 0) ∧
    (∀ a b, jetTrunc N (fun ε => ((A_tr ε (y_j ε) (k_j ε) (u_j0 ε))⁻¹ * A_tr ε (y_i ε) (k_i ε) (u_i1 ε)) a b) =
      jetTrunc N (fun ε => A_tr ε (y_i ε) (k_i ε) (τ_phys ε) a b)) ∧
    (∀ a b, jetTrunc N (fun ε => (trFrameMat (F_hit ε (y_j ε)))⁻¹ a b) =
      jetTrunc N (fun ε => (trFrameMat (F_hit ε (y_p ε)))⁻¹ a b)) := by
  have hyi_pi : AnalyticAt ℂ y_i 0 := AnalyticAt.pi hyi_an
  have hki_pi : AnalyticAt ℂ k_i 0 := AnalyticAt.pi hki_an
  have hyj_pi : AnalyticAt ℂ y_j 0 := AnalyticAt.pi hyj_an
  have hkj_pi : AnalyticAt ℂ k_j 0 := AnalyticAt.pi hkj_an
  have hyp_pi : AnalyticAt ℂ y_p 0 := AnalyticAt.pi hyp_an
  have hspvp_pi : AnalyticAt ℂ (fun ε => (s_p ε)⁻¹ • v_p ε) 0 :=
    AnalyticAt.pi fun c => (hsp_an.fun_inv hsp0_ne).fun_mul (hvp_an c)
  let A_ip : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_i ε) (k_i ε) (τ_phys ε)
  let A_iτ : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_i ε) (k_i ε) (u_i1 ε)
  let A_j0 : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_j ε) (k_j ε) (u_j0 ε)
  let MF_j : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (F_hit ε (y_j ε))
  let MF_p : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (F_hit ε (y_p ε))
  have hAip_an : ∀ a b, AnalyticAt ℂ (fun ε => A_ip ε a b) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hτp_an (by rw [hτp0]; exact hui1_0_lt)
  have hAiτ_an : ∀ a b, AnalyticAt ℂ (fun ε => A_iτ ε a b) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hui1_an hui1_0_lt
  have hAj0_an : ∀ a b, AnalyticAt ℂ (fun ε => A_j0 ε a b) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyj_pi hyj0_lt hkj_pi hkj0_lt huj0_an (by simpa [huj0_0] using hT_pos)
  have hAj0_det : (A_j0 0).det ≠ 0 := by dsimp only [A_j0]; rw [hAj0_0, Matrix.det_one]; exact one_ne_zero
  have hAj0inv_an := AnalyticMatrixInverse.analyticAt_inverse_component A_j0 hAj0_an hAj0_det
  have hAp_an : ∀ p q, AnalyticAt ℂ (fun ε => A_tr ε (y_p ε) ((s_p ε)⁻¹ • v_p ε) (u_j0 ε) p q) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyp_pi (by rw [hyp0]; exact hyj0_lt)
      hspvp_pi (by rw [hspinv_vp0]; exact hkj0_lt) huj0_an (by simpa [huj0_0] using hT_pos)
  have hmul_eq : ∀ a b, jetTrunc N (fun ε => (A_j0 ε * A_ip ε) a b) = jetTrunc N (fun ε => A_iτ ε a b) := fun a b => by
    have hAj_eq : ∀ p q, jetTrunc N (fun ε => A_j0 ε p q) = jetTrunc N (fun ε => A_tr ε (y_p ε) ((s_p ε)⁻¹ • v_p ε) (u_j0 ε) p q) := fun p q =>
      c3b_comp_congr_2 compCong N
        (fun u : ℂ × Point × Point => A_tr u.1 u.2.1 u.2.2 (u_j0 u.1) p q)
        y_j y_p k_j (fun ε => (s_p ε)⁻¹ • v_p ε) (y_j 0) (k_j 0) rfl rfl
        hyj_an hyp_an hkj_an (fun c => (hsp_an.fun_inv hsp0_ne).fun_mul (hvp_an c))
        (c3b_analyticAt_Atr_comp hA_tr_an hη (analyticAt_fst (p := ((0 : ℂ), (y_j 0, k_j 0)))) rfl
          (c3b_snd_fst _) hyj0_lt
          (c3b_snd_snd _) hkj0_lt
          (c3b_fst_comp huj0_an) (by simpa [huj0_0] using hT_pos) p q)
        hyj_eq_yp hkj_eq_spvp
    exact (c3b_jt_mat_mul_congr jetCalc N hAj0_an hAp_an hAip_an hAip_an hAj_eq (fun _ _ => rfl) a b).trans
      ((c3b_jt_congr jetCalc N (hcoc_ev.mono fun ε hε => congrFun (congrFun hε a) b)).trans
        (c3b_comp_congr_1 compCong N
          (fun u : ℂ × ℂ => A_tr u.1 (y_i u.1) (k_i u.1) u.2 a b)
          (fun ε => τ_phys ε + (s_p ε)⁻¹ * u_j0 ε) u_i1 (u_i1 0) (by simp [hτp0, huj0_0])
          (hτp_an.fun_add ((hsp_an.fun_inv hsp0_ne).fun_mul huj0_an)) hui1_an
          (c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_fst rfl (c3b_fst_comp hyi_pi) hyi0_lt
            (c3b_fst_comp hki_pi) hki0_lt analyticAt_snd hui1_0_lt a b)
          hui1_eq_sum.symm))
  have hcoc_eq : ∀ a b, jetTrunc N (fun ε => ((A_j0 ε)⁻¹ * A_iτ ε) a b) = jetTrunc N (fun ε => A_ip ε a b) := fun a b => by
    have hR_ev : (fun ε => A_ip ε a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => ((A_j0 ε)⁻¹ * (A_j0 ε * A_ip ε)) a b := by
      filter_upwards [(AnalyticMatrixInverse.analyticAt_det A_j0 hAj0_an).continuousAt.eventually_ne hAj0_det] with ε hdet
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
    rw [c3b_jt_congr jetCalc N hR_ev]
    exact c3b_jt_mat_mul_congr jetCalc N hAj0inv_an hAj0inv_an hAiτ_an (c3b_analyticAt_matMul hAj0_an hAip_an)
      (fun _ _ => rfl) (fun p q => (hmul_eq p q).symm) a b
  have hMFj_an := c3b_analyticAt_trFrameMat (c3b_analyticAt_Fhit_comp hF_hit_an hη analyticAt_id rfl hyj_pi hyj0_lt)
  have hMFj_0 : MF_j 0 = 1 := by simp [MF_j, hF_hit_0 _ (c3b_mem_ball_zero.2 hyj0_lt), c3b_trFrameMat_one]
  have hMFp_an := c3b_analyticAt_trFrameMat (c3b_analyticAt_Fhit_comp hF_hit_an hη analyticAt_id rfl hyp_pi (by rw [hyp0]; exact hyj0_lt))
  have hMFp_0 : MF_p 0 = 1 := by simp [MF_p, hyp0, hF_hit_0 _ (c3b_mem_ball_zero.2 hyj0_lt), c3b_trFrameMat_one]
  have hMFpinv_an := AnalyticMatrixInverse.analyticAt_inverse_component MF_p hMFp_an (by rw [hMFp_0, Matrix.det_one]; exact one_ne_zero)
  have hMFj_eq_p : ∀ a b, jetTrunc N (fun ε => (MF_j ε)⁻¹ a b) = jetTrunc N (fun ε => (MF_p ε)⁻¹ a b) :=
    c3b_jt_mat_inv_congr jetCalc N hMFj_an hMFp_an (by rw [hMFj_0, Matrix.det_one]; exact one_ne_zero)
      (fun a b => c3b_comp_congr compCong N (fun p : ℂ × Point => trFrameMat (F_hit p.1 p.2) a b)
        y_j y_p (y_j 0) rfl hyj_an hyp_an
        (c3b_analyticAt_trFrameMat (M := fun p : ℂ × Point => F_hit p.1 p.2)
          (fun p q => hF_hit_an p q (0, y_j 0) ⟨Metric.mem_ball_self hη, c3b_mem_ball_zero.2 hyj0_lt⟩) a b) hyj_eq_yp)
  exact ⟨hAip_an, hMFpinv_an, hcoc_eq, hMFj_eq_p⟩

private theorem c3b_overlap_bundle
    (c2 : T_5_9_isometry_geodesic_tractor_v1)
    (flowReparam : T_4_2_flow_reparam)
    (trCocycle : T_4_2_tractor_transport_cocycle)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {P : GenerationPresentation} {C : GenerationStage N} {R : SourceStageReadout}
    {η ρ₀ R_hit T_hit δ_big R_big δ_sm R_sm ρ_ray : ℝ}
    {g_off : ℂ → MetricField} {toNormal : ℂ → MPt → MPt}
    {F_hit : ℂ → Point → Matrix Index Index ℂ} {γ_hit : ℂ → Point → Point → ℂ → Point}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {physicalHitTime : ℂ → K5Chart → P9Pt → ℂ} {chartToPhysical : ℂ → K5Chart → P9Pt → P9Pt}
    {affineSlope affineOrigin : ℂ → K5Chart → P9Pt → ℂ}
    (hP : IsGenerationPresentation P)
    (hC : IsFiniteContactStage C) (hR : IsSourceStageReadout C R) (hAn : IsAnalyticSourceReadout C R)
    (hMul : IsStrictSourceContactMultiplierV2 C R) (hSel : IsStrictSourceSelectedTractorV2 Λ C R)
    (hAff : IsStrictSourceAffineOverlapV2 Λ C R)
    (hη : 0 < η) (hRhit : 0 < R_hit) (hRρ : R_hit < ρ₀) (hρray : 0 < ρ_ray) (hρT : ρ_ray < T_hit)
    (hδlt : δ_sm < δ_big) (hRlt : R_sm < R_big) (hR2 : R_big < 2)
    (hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (hBig : ∀ i, ∀ w ∈ k5Tube δ_big R_big,
      (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, 0)) ∧
      R.lift.rayPoint 0 i w 0 = ft2RayBase i w ∧ ‖ft2RayBase i w‖ < R_hit)
    (hRayGeo : ∀ i, ∀ z ∈ C.chart i, Metric.ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ + (2 * ρ_ray) * ‖ft2RayDir i z‖ < R_hit)
    (hHit0 : ∀ i j, ∀ z ∈ C.overlap i j, R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < min ρ_ray (T_hit / 4))
    (hDens0 : ∀ x ∈ Metric.ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (hg_off_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) ρ₀))
    (htoNormal_an : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) ρ₀))
    (hF_hit_an : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F_hit v.1 v.2 a b)
      (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : Point) R_hit))
    (hγ_hit_an : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hA_tr_an : ∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (Metric.ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hg_off_0 : ∀ x ∈ Metric.ball (0 : Point) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x)
    (hF_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, F_hit 0 x = 1)
    (hγ_hit_0 : ∀ x ∈ Metric.ball (0 : Point) R_hit, ∀ v ∈ Metric.ball (0 : Point) 5,
      ∀ t ∈ Metric.ball (0 : ℂ) T_hit, γ_hit 0 x v t = x + t • v)
    (hHitFlow : ∀ ε ∈ Metric.ball (0 : ℂ) η,
      IsMarkedRadialNormalOn (g_off ε) ρ₀ ∧
      (∀ x ∈ Metric.ball (0 : MPt) ρ₀, ∀ a b : Index,
        ActualNonlinearMetricPullback.pullback (toNormal ε) (g_off ε) x a b = R.lift.rawMetric ε x a b) ∧
      IsHitFlowData (g_off ε) (F_hit ε) (γ_hit ε) ρ₀ R_hit 5 T_hit ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε) ∧
      IsHitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart))
    (hFields : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => physicalHitTime v.1 i v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => chartToPhysical v.1 i v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineSlope v.1 i v.2) (0, w) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => affineOrigin v.1 i v.2) (0, w) ∧
      physicalHitTime 0 i w = 0 ∧ chartToPhysical 0 i w = generationFlatToPhysical w ∧
      affineSlope 0 i w = generationHilbertFrameSign i ∧ affineOrigin 0 i w = 0)
    (hOv_phys : ∀ i j, ∀ z ∈ C.overlap i j, ∀ q : Fin 5,
      jetTrunc N (fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => chartToPhysical ε j (φ i j z) q) =
      jetTrunc N (fun ε => hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j (chartToPhysical ε i z) q))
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
    let bundleToPhysical : ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ := fun ε i' w =>
      (trFrameMat (F_hit ε (hitBase (P.physicalChart i') (chartToPhysical ε i' w))))⁻¹ *
        (A_tr ε (hitBase (P.physicalChart i') (chartToPhysical ε i' w))
          (canonDir (F_hit ε) (P.physicalChart i') (chartToPhysical ε i' w)) (affineOrigin ε i' w))⁻¹ *
        trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i' w 0))
    ∀ q r : Fin 6,
      jetTrunc N (fun ε => match R.lift.raw ε with
        | (_, _, ψ, _, _, _, G, _, _, _, _) => (bundleToPhysical ε j (ψ i j z) * G i j z) q r) =
      jetTrunc N (fun ε =>
        (tractorTransition (F_hit ε) (γ_hit ε) (A_tr ε) T_hit P.physicalChart
          (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart) i j (chartToPhysical ε i z) *
          bundleToPhysical ε i z) q r) := by
  intro bundleToPhysical
  let φ : ℂ → P9Pt → P9Pt := fun ε w => match R.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j w
  let G_src : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => match R.lift.raw ε with | (_, _, _, _, _, _, G, _, _, _, _) => G i j z
  let τ_src : ℂ → ℂ := fun ε => R.lift.hitTime ε i j z
  let c_i := P.physicalChart i; let c_j := P.physicalChart j
  have hT_pos : 0 < T_hit := hρray.trans hρT
  have hzi : z ∈ C.chart i := (hC.2.1 i j).2 hz
  have hz_tube : z ∈ k5Tube δ_sm R_sm := hChart i hzi
  have hz_big : z ∈ k5Tube δ_big R_big := c3b_closure_k5Tube_subset hδlt hRlt (subset_closure hz_tube)
  have hφ0 : φ 0 z = k5Transition i j z := hMul.2.2 i j z hz
  have hzj_ov : φ 0 z ∈ C.overlap j i := by
    have hpt : (fun q => residue N (C.point i j z q)) = φ 0 z := funext fun q => by rw [(hR.2.2.2.2 i j z hz q).2, c3b_residue_jetTrunc]
    rw [← hpt]; exact (hC.2.2.2.2.2.1 i j z hz).1
  have hzj_ch : φ 0 z ∈ C.chart j := (hC.2.1 j i).2 hzj_ov
  have hzj_tube : φ 0 z ∈ k5Tube δ_sm R_sm := hChart j hzj_ch
  have hzj_big : φ 0 z ∈ k5Tube δ_big R_big := c3b_closure_k5Tube_subset hδlt hRlt (subset_closure hzj_tube)
  have hτ_mem : τ_src 0 ∈ Metric.ball (0 : ℂ) ρ_ray := by
    dsimp only [τ_src]; rw [c3b_mem_ball_zero, (hHit0 i j z hz).1]; exact (hHit0 i j z hz).2.trans_le (min_le_left _ _)
  have hτ_an : AnalyticAt ℂ τ_src 0 := (hAn.2.2.2.2.2.1 i j z hz).1
  have hφz_an : ∀ q : Fin 5, AnalyticAt ℂ (fun ε => φ ε z q) 0 := fun q => c3b_slice_eps (hR.2.2.2.2 i j z hz q).1
  have hx_match : ∀ b : Index, jetTrunc N (fun ε => R.lift.rayPoint ε i z (τ_src ε) b) =
      jetTrunc N (fun ε => R.lift.rayPoint ε j (φ ε z) 0 b) := (hR.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1
  let w_i : ℂ → P9Pt := fun ε => chartToPhysical ε i z; let w_j : ℂ → P9Pt := fun ε => chartToPhysical ε j (φ ε z)
  let y_i : ℂ → MPt := fun ε => hitBase c_i (w_i ε); let k_i : ℂ → MPt := fun ε => canonDir (F_hit ε) c_i (w_i ε)
  let y_j : ℂ → MPt := fun ε => hitBase c_j (w_j ε); let k_j : ℂ → MPt := fun ε => canonDir (F_hit ε) c_j (w_j ε)
  let s_i : ℂ → ℂ → ℂ := fun ε τ => p59PhysicalAffineParam R affineSlope physicalHitTime ε i z τ
  let u_i1 : ℂ → ℂ := fun ε => s_i ε (τ_src ε); let u_j0 : ℂ → ℂ := fun ε => affineOrigin ε j (φ ε z)
  have hwi_an : ∀ q, AnalyticAt ℂ (fun ε => w_i ε q) 0 := fun q => c3b_slice_eps ((hFields i z hz_tube).2.1 q)
  have hwj_an : ∀ q, AnalyticAt ℂ (fun ε => w_j ε q) 0 := fun q => c3b_slice_curve ((hFields j (φ 0 z) hzj_tube).2.1 q) (AnalyticAt.pi hφz_an)
  have hyi_an := c3b_analyticAt_hitBase (c := c_i) hwi_an; have hyj_an := c3b_analyticAt_hitBase (c := c_j) hwj_an
  have hyi0 : y_i 0 = ft2RayBase i z := by simp [y_i, w_i, (hFields i z hz_tube).2.2.2.2.2.1, c_i, hP.2.2.2.1 i, ← c3b_ft2RayBase_eq_hitBase]
  have hyj0 : y_j 0 = ft2RayBase j (φ 0 z) := by simp [y_j, w_j, (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.1, c_j, hP.2.2.2.1 j, ← c3b_ft2RayBase_eq_hitBase]
  have hyi0_lt : ‖y_i 0‖ < R_hit := by rw [hyi0]; exact (hBig i z hz_big).2.2
  have hyj0_lt : ‖y_j 0‖ < R_hit := by rw [hyj0]; exact (hBig j (φ 0 z) hzj_big).2.2
  have hki_an := c3b_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hwi_an hyi0_lt
  have hkj_an := c3b_analyticAt_canonDir hF_hit_an hη analyticAt_id rfl hwj_an hyj0_lt
  have hki0_lt : ‖k_i 0‖ < 5 := by
    have h1 : k_i 0 = (F_hit 0 (y_i 0)).mulVec (nullDir c_i (-z 2, -z 4)) := by
      simp [k_i, canonDir, y_i, w_i, (hFields i z hz_tube).2.2.2.2.2.1, hitDir, generationFlatToPhysical]
    rw [h1]; exact (hHitFlow 0 (Metric.mem_ball_self hη)).2.2.1.2.2.2.2.2.2.2.1 c_i (y_i 0) (-z 2, -z 4) hyi0_lt
      (by simpa using hz_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hz_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hkj0_lt : ‖k_j 0‖ < 5 := by
    have h1 : k_j 0 = (F_hit 0 (y_j 0)).mulVec (nullDir c_j (-(φ 0 z) 2, -(φ 0 z) 4)) := by
      simp [k_j, canonDir, y_j, w_j, (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.1, hitDir, generationFlatToPhysical]
    rw [h1]; exact (hHitFlow 0 (Metric.mem_ball_self hη)).2.2.1.2.2.2.2.2.2.2.1 c_j (y_j 0) (-(φ 0 z) 2, -(φ 0 z) 4) hyj0_lt
      (by simpa using hzj_tube.2.2.2.1.trans (hRlt.trans hR2)) (by simpa using hzj_tube.2.2.2.2.trans (hRlt.trans hR2))
  have hui1_an := c3b_slice_curve ((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.1 hτ_an
  have hui1_0_lt : ‖u_i1 0‖ < T_hit := c3b_mem_ball_zero.1 ((hSingle i z hzi).2 (τ_src 0) hτ_mem).1
  have huj0_an := c3b_slice_curve (hFields j (φ 0 z) hzj_tube).2.2.2.1 (AnalyticAt.pi hφz_an)
  have huj0_0 : u_j0 0 = 0 := (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.2.2
  have horig_i_an := c3b_slice_eps (hFields i z hz_tube).2.2.2.1
  have horig_i0 : affineOrigin 0 i z = 0 := (hFields i z hz_tube).2.2.2.2.2.2.2
  -- Step 1: Flat ray & C2 Clause 3 transport on chart `i`
  have hray_in_ρ₀ : ∀ t ∈ Metric.ball (0 : ℂ) ρ_ray, R.lift.rayPoint 0 i z t ∈ Metric.ball (0 : MPt) ρ₀ := fun t ht =>
    (c3b_overlap_flat_ray jetCalc hP hAn hSel hRρ hρray hδlt hRlt hR2 hChart
      (fun i' w hw => ⟨(hBig i' w hw).2.1, (hBig i' w hw).2.2⟩) hRayGeo hDens0 hg_off_0 hF_hit_0 hγ_hit_0
      (hHitFlow 0 (Metric.mem_ball_self hη)).2.2.1 hzi (hFields i z hz_tube).2.2.2.2.2.1 (hFields i z hz_tube).2.2.2.2.2.2.1
      (fun u hu => ⟨((hSingle i z hzi).2 u hu).1, fun a => (((hSingle i z hzi).2 u hu).2.2 a).2⟩) t ht).2
  obtain ⟨U_i, hUi_V2, hUi_G⟩ := hAff.2 i z hzi
  have hUi_tr := hUi_V2.2.2.2.2
  have hJU_eq := c3b_overlap_shifted_transport c2 jetCalc compCong hAn hSel hη hRhit hRρ hρray hρT
    hg_off_an htoNormal_an hγ_hit_an hA_tr_an hg_off_0
    (fun ε hε => ⟨(hHitFlow ε hε).1, (hHitFlow ε hε).2.1, (hHitFlow ε hε).2.2.1, (hHitFlow ε hε).2.2.2.1⟩)
    hzi (hRayGeo i z hzi).1 hray_in_ρ₀ hUi_tr (c3b_slice_eps (hFields i z hz_tube).1) (hFields i z hz_tube).2.2.2.2.1
    (c3b_slice_eps (hFields i z hz_tube).2.2.1) horig_i_an horig_i0 hyi_an hki_an hyi0_lt hki0_lt
    (hSingle i z hzi).1 (hSingle i z hzi).2 hτ_an hτ_mem
  let J0_i : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z 0))
  let Jτ_i : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε)))
  let J0_j : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε j (φ ε z) 0))
  let A_i0 : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_i ε) (k_i ε) (affineOrigin ε i z)
  let A_iτ : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_i ε) (k_i ε) (u_i1 ε)
  let A_j0 : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_j ε) (k_j ε) (u_j0 ε)
  let MF_i : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (F_hit ε (y_i ε))
  let MF_j : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (F_hit ε (y_j ε))
  have hyi_pi : AnalyticAt ℂ y_i 0 := AnalyticAt.pi hyi_an
  have hki_pi : AnalyticAt ℂ k_i 0 := AnalyticAt.pi hki_an
  have hyj_pi : AnalyticAt ℂ y_j 0 := AnalyticAt.pi hyj_an
  have hkj_pi : AnalyticAt ℂ k_j 0 := AnalyticAt.pi hkj_an
  have hφz_pi : AnalyticAt ℂ (fun ε => φ ε z) 0 := AnalyticAt.pi hφz_an
  have hAi0_an : ∀ a b, AnalyticAt ℂ (fun ε => A_i0 ε a b) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt horig_i_an (by simpa [horig_i0] using hT_pos)
  have hAi0_0 : A_i0 0 = 1 := by simpa [A_i0, horig_i0] using ((hHitFlow 0 (Metric.mem_ball_self hη)).2.2.2.1.2 (y_i 0) (k_i 0) hyi0_lt hki0_lt).1
  have hAi0inv_an := AnalyticMatrixInverse.analyticAt_inverse_component A_i0 hAi0_an (by rw [hAi0_0, Matrix.det_one]; exact one_ne_zero)
  have hAiτ_an : ∀ a b, AnalyticAt ℂ (fun ε => A_iτ ε a b) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyi_pi hyi0_lt hki_pi hki0_lt hui1_an hui1_0_lt
  have hAj0_an : ∀ a b, AnalyticAt ℂ (fun ε => A_j0 ε a b) 0 :=
    c3b_analyticAt_Atr_comp hA_tr_an hη analyticAt_id rfl hyj_pi hyj0_lt hkj_pi hkj0_lt huj0_an (by simpa [huj0_0] using hT_pos)
  have hAj0_0 : A_j0 0 = 1 := by simpa [A_j0, huj0_0] using ((hHitFlow 0 (Metric.mem_ball_self hη)).2.2.2.1.2 (y_j 0) (k_j 0) hyj0_lt hkj0_lt).1
  have hAj0inv_an := AnalyticMatrixInverse.analyticAt_inverse_component A_j0 hAj0_an (by rw [hAj0_0, Matrix.det_one]; exact one_ne_zero)
  have hMFi_an : ∀ a b, AnalyticAt ℂ (fun ε => MF_i ε a b) 0 := c3b_analyticAt_trFrameMat (c3b_analyticAt_Fhit_comp hF_hit_an hη analyticAt_id rfl hyi_pi hyi0_lt)
  have hMFi_0 : MF_i 0 = 1 := by simp [MF_i, hF_hit_0 _ (c3b_mem_ball_zero.2 hyi0_lt), c3b_trFrameMat_one]
  have hMFj_an : ∀ a b, AnalyticAt ℂ (fun ε => MF_j ε a b) 0 := c3b_analyticAt_trFrameMat (c3b_analyticAt_Fhit_comp hF_hit_an hη analyticAt_id rfl hyj_pi hyj0_lt)
  have hMFj_0 : MF_j 0 = 1 := by simp [MF_j, hF_hit_0 _ (c3b_mem_ball_zero.2 hyj0_lt), c3b_trFrameMat_one]
  have hMFjinv_an := AnalyticMatrixInverse.analyticAt_inverse_component MF_j hMFj_an (by rw [hMFj_0, Matrix.det_one]; exact one_ne_zero)
  have hxj0_an : ∀ c, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε j (φ ε z) 0 c) 0 := fun c =>
    c3b_comp ((hBig j (φ 0 z) hzj_big).1 c) (analyticAt_id.prod (hφz_pi.prod analyticAt_const)) rfl
  have hxiτ_an : ∀ c, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (τ_src ε) c) 0 := fun c =>
    c3b_slice_curve ((hAn.2.2.2.1 i z (Or.inl hzi) (τ_src 0) ((hRayGeo i z hzi).1 hτ_mem)).1 c) hτ_an
  have hxj0_pi : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε j (φ ε z) 0) 0 := AnalyticAt.pi hxj0_an
  have hxiτ_pi : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (τ_src ε)) 0 := AnalyticAt.pi hxiτ_an
  have hJ0i_an : ∀ a b, AnalyticAt ℂ (fun ε => J0_i ε a b) 0 := c3b_analyticAt_trFrameMat (c3b_analyticAt_p59FderivMatrix jetCalc htoNormal_an hη analyticAt_id rfl
    (AnalyticAt.pi fun c => c3b_comp ((hBig i z hz_big).1 c) (analyticAt_id.prod (analyticAt_const.prod analyticAt_const)) rfl)
    (hray_in_ρ₀ 0 (Metric.mem_ball_self hρray)))
  have hJτi_an : ∀ a b, AnalyticAt ℂ (fun ε => Jτ_i ε a b) 0 := c3b_analyticAt_trFrameMat (c3b_analyticAt_p59FderivMatrix jetCalc htoNormal_an hη analyticAt_id rfl hxiτ_pi (hray_in_ρ₀ _ hτ_mem))
  have hJ0j_an : ∀ a b, AnalyticAt ℂ (fun ε => J0_j ε a b) 0 := c3b_analyticAt_trFrameMat (c3b_analyticAt_p59FderivMatrix jetCalc htoNormal_an hη analyticAt_id rfl hxj0_pi
    (by rw [(hBig j (φ 0 z) hzj_big).2.1, ← hyj0]; exact Metric.ball_subset_ball hRρ.le (c3b_mem_ball_zero.2 hyj0_lt)))
  have hJ0j_eq_Jτi : ∀ a b, jetTrunc N (fun ε => J0_j ε a b) = jetTrunc N (fun ε => Jτ_i ε a b) := by
    have hJac_eq : ∀ p q : Index, jetTrunc N (fun ε => p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε j (φ ε z) 0) p q) =
        jetTrunc N (fun ε => p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε)) p q) := fun p q => by
      have h1 := c3b_analyticAt_param_fderiv jetCalc ((c3b_proj_an p).comp
        (htoNormal_an (0, y_j 0) ⟨Metric.mem_ball_self hη, Metric.ball_subset_ball hRρ.le (c3b_mem_ball_zero.2 hyj0_lt)⟩)) q
      have hxj0_eq_yj0 : R.lift.rayPoint 0 j (φ 0 z) 0 = y_j 0 := by rw [(hBig j (φ 0 z) hzj_big).2.1, ← hyj0]
      have hyj0_ρ₀ : y_j 0 ∈ Metric.ball (0 : MPt) ρ₀ := Metric.ball_subset_ball hRρ.le (c3b_mem_ball_zero.2 hyj0_lt)
      have hL_ev : (fun ε => p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε j (φ ε z) 0) p q) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => fderiv ℂ (fun y => toNormal ε y p) (R.lift.rayPoint ε j (φ ε z) 0) (Pi.single q 1) := by
        filter_upwards [(continuousAt_id.prodMk hxj0_pi.continuousAt).eventually
            (((Metric.isOpen_ball (x := (0 : ℂ)) (ε := η)).prod
              (Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀))).mem_nhds
              ⟨Metric.mem_ball_self hη, by change R.lift.rayPoint 0 j (φ 0 z) 0 ∈ Metric.ball (0 : MPt) ρ₀; rw [hxj0_eq_yj0]; exact hyj0_ρ₀⟩)] with ε hε
        exact (c3b_fderiv_apply (v := Pi.single q 1) (c3b_slice_x (htoNormal_an _ hε)).differentiableAt p).symm
      have hR_ev : (fun ε => p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i z (τ_src ε)) p q) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => fderiv ℂ (fun y => toNormal ε y p) (R.lift.rayPoint ε i z (τ_src ε)) (Pi.single q 1) := by
        filter_upwards [(continuousAt_id.prodMk hxiτ_pi.continuousAt).eventually
            (((Metric.isOpen_ball (x := (0 : ℂ)) (ε := η)).prod
              (Metric.isOpen_ball (x := (0 : MPt)) (ε := ρ₀))).mem_nhds
              ⟨Metric.mem_ball_self hη, hray_in_ρ₀ _ hτ_mem⟩)] with ε hε
        exact (c3b_fderiv_apply (v := Pi.single q 1) (c3b_slice_x (htoNormal_an _ hε)).differentiableAt p).symm
      rw [c3b_jt_congr jetCalc N hL_ev, c3b_jt_congr jetCalc N hR_ev]
      exact c3b_comp_congr compCong N
        (fun u : ℂ × MPt => fderiv ℂ (fun y => toNormal u.1 y p) u.2 (Pi.single q 1))
        (fun ε => R.lift.rayPoint ε j (φ ε z) 0) (fun ε => R.lift.rayPoint ε i z (τ_src ε)) (y_j 0) hxj0_eq_yj0
        hxj0_an hxiτ_an h1 (fun c => (hx_match c).symm)
    exact c3b_jt_trFrameMat_congr hJac_eq
  -- Step 2: Physical hit time `τ_phys` & time match via split lemmas
  have hγi_0_eq_yj0 : γ_hit 0 (y_i 0) (k_i 0) (u_i1 0) = y_j 0 := funext fun a => by
    have h3 : R.lift.rayPoint 0 i z (τ_src 0) = ft2RayBase j (φ 0 z) := funext fun b => by
      simpa [(hBig j (φ 0 z) hzj_big).2.1] using c3b_jt_eval_zero jetCalc N (hx_match b)
    have h4 : toNormal 0 (R.lift.rayPoint 0 i z (τ_src 0)) = y_j 0 := by
      rw [h3, (hg_off_0 _ (Metric.ball_subset_ball hRρ.le (c3b_mem_ball_zero.2 (hBig j (φ 0 z) hzj_big).2.2))).2, hyj0]
    exact (c3b_jt_eval_zero jetCalc N (((hSingle i z hzi).2 (τ_src 0) hτ_mem).2.2 a).1).symm.trans (congrFun h4 a)
  obtain ⟨τ_phys, hτp_an, hτp0, hτp_eq, hyp_an, hyp0, hvp_an, hFp_an, hup_an, hsp_an, hsp0_ne, hwp0_eq_wj0, hspinv_vp0⟩ :=
    c3b_overlap_hit_root jetCalc compInv hP hMul hη hF_hit_an hγ_hit_an hF_hit_0 hγ_hit_0
      hz (φz := fun ε => φ ε z) hφ0 hwi_an
      (hFields i z hz_tube).2.2.2.2.2.1 (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.1
      hyi0_lt hyj0_lt hki0_lt hui1_0_lt hγi_0_eq_yj0
  let y_p : ℂ → MPt := fun ε => γ_hit ε (y_i ε) (k_i ε) (τ_phys ε)
  let v_p : ℂ → MPt := fun ε => deriv (γ_hit ε (y_i ε) (k_i ε)) (τ_phys ε)
  let u_p : ℂ → MPt := fun ε => (F_hit ε (y_p ε))⁻¹.mulVec (v_p ε)
  let s_p : ℂ → ℂ := fun ε => u_p ε (p1Hat c_j.1, p1Hat c_j.2)
  let w_p : ℂ → P9Pt := fun ε => p59ChartToPhysical c_j (y_p ε) (u_p ε)
  let φ_phys : ℂ → P9Pt := fun ε => hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart i j (w_i ε)
  have hhit_ev := c3b_overlap_hit_ev flowReparam trCocycle hη hT_pos hRlt hR2 hF_hit_0
    (fun ε hε => ⟨(hHitFlow ε hε).2.2.1, (hHitFlow ε hε).2.2.2.1, (hHitFlow ε hε).2.2.2.2⟩)
    hz_tube hzj_tube (w_i := w_i) (w_j := w_j) (w_p := w_p) (y_p := y_p) (v_p := v_p) (u_p := u_p)
    (u_j0 := u_j0) (τ_phys := τ_phys) (s_p := s_p)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hwi_an (hFields i z hz_tube).2.2.2.2.2.1 (hFields j (φ 0 z) hzj_tube).2.2.2.2.2.1
    hyi0_lt hyj0_lt hki0_lt hkj0_lt hki_pi huj0_an huj0_0
    hτp_an (by rw [hτp0]; exact hui1_0_lt) hτp_eq hyp_an hyp0 hvp_an hFp_an hup_an hsp0_ne hwp0_eq_wj0 hspinv_vp0
  obtain ⟨hyj_eq_yp, hkj_eq_spvp⟩ := c3b_overlap_hit_jets jetCalc compCong hη hF_hit_an
    (w_j := w_j) (w_p := w_p) (w_hit := φ_phys) (y_p := y_p) (v_p := v_p) (u_p := u_p) (s_p := s_p)
    (fun _ => rfl) (fun _ => rfl) hwj_an hyp_an hup_an hsp_an hsp0_ne hyj0_lt (hOv_phys i j z hz)
    (hhit_ev.mono fun ε hε => ⟨hε.1, hε.2.2.1, hε.2.2.2.1⟩)
  have hui1_eq_sum : jetTrunc N u_i1 = jetTrunc N (fun ε => τ_phys ε + (s_p ε)⁻¹ * u_j0 ε) :=
    c3b_overlap_time_match jetCalc compInv compCong hP hC hAn hSel hη hRρ hρray hT_pos hδlt hRlt hR2
      hChart hBig (fun i' w hw => (hRayGeo i' w hw).1) htoNormal_an hF_hit_an hγ_hit_an hF_hit_0 hγ_hit_0
      (hHitFlow 0 (Metric.mem_ball_self hη)).2.2.1
      (fun i' w hw => let h := hFields i' w hw; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
      (fun i' w hw => ⟨(hSingle i' w hw).1, fun t ht => ⟨((hSingle i' w hw).2 t ht).1, ((hSingle i' w hw).2 t ht).2.1, fun a => (((hSingle i' w hw).2 t ht).2.2 a).1⟩⟩)
      hzi hφz_an hzj_ch hzj_tube hzj_big hτ_an hτ_mem (hray_in_ρ₀ _ hτ_mem) hx_match hxiτ_an hxj0_an
      hyi_an hki_an hyj_an hkj_an hyj0 hyi0_lt hki0_lt hyj0_lt hkj0_lt
      hτp_an hτp0 hyp_an hvp_an hsp_an hsp0_ne huj0_an huj0_0
      (hhit_ev.mono fun ε hε => hε.2.2.2.2.1) hyj_eq_yp hkj_eq_spvp
  -- Step 3: Cocycle & final matrix assembly
  let A_ip : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => A_tr ε (y_i ε) (k_i ε) (τ_phys ε)
  let MF_p : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε => trFrameMat (F_hit ε (y_p ε))
  obtain ⟨hAip_an, hMFpinv_an, hcoc_eq, hMFj_eq_p⟩ :=
    c3b_overlap_bundle_cocycle jetCalc compCong hη hT_pos hF_hit_an hA_tr_an hF_hit_0
      hyi_an hki_an hyj_an hkj_an hyp_an hvp_an hui1_an huj0_an hτp_an hsp_an
      hyi0_lt hki0_lt hui1_0_lt hyj0_lt hkj0_lt huj0_0 hτp0 hyp0 hsp0_ne hspinv_vp0
      hAj0_0 (hhit_ev.mono fun ε hε => hε.2.2.2.2.2) hyj_eq_yp hkj_eq_spvp hui1_eq_sum
  intro q r
  have hG_an : ∀ a b, AnalyticAt ℂ (fun ε => G_src ε a b) 0 := fun a b => c3b_slice_eps ((hAn.2.2.2.2.2.1 i j z hz).2.2 a b)
  have hUiτ_an : ∀ a b, AnalyticAt ℂ (fun ε => U_i ε (τ_src ε) a b) 0 := fun a b => c3b_slice_curve (hUi_tr.1 (τ_src 0) ((hRayGeo i z hzi).1 hτ_mem) a b) hτ_an
  have hR_simp : (fun ε => (tractorTransition (F_hit ε) (γ_hit ε) (A_tr ε) T_hit P.physicalChart
        (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart) i j (w_i ε) * bundleToPhysical ε i z) q r) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ((MF_p ε)⁻¹ * A_ip ε * ((A_i0 ε)⁻¹ * J0_i ε)) q r := by
    filter_upwards [hhit_ev, (AnalyticMatrixInverse.analyticAt_det MF_i hMFi_an).continuousAt.eventually_ne
        (by rw [hMFi_0, Matrix.det_one]; exact one_ne_zero)] with ε hε hdet
    unfold tractorTransition bundleToPhysical
    have hmul : MF_i ε * (MF_i ε)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
    have h1 : (trFrameMat (F_hit ε (hitBase c_j (φ_phys ε))))⁻¹ *
        A_tr ε (y_i ε) (k_i ε) (hitTime (F_hit ε) (γ_hit ε) T_hit P.physicalChart
          (hitTransition (F_hit ε) (γ_hit ε) T_hit R_hit P.physicalChart) i j (w_i ε)) *
        MF_i ε * ((MF_i ε)⁻¹ * (A_i0 ε)⁻¹ * J0_i ε) = (MF_p ε)⁻¹ * A_ip ε * ((A_i0 ε)⁻¹ * J0_i ε) := by
      have hφ1 : φ_phys ε = w_p ε := hε.1.symm
      rw [hφ1, hε.2.2.1, ← hε.2.1]
      change (MF_p ε)⁻¹ * A_ip ε * MF_i ε * ((MF_i ε)⁻¹ * (A_i0 ε)⁻¹ * J0_i ε) = _
      calc (MF_p ε)⁻¹ * A_ip ε * MF_i ε * ((MF_i ε)⁻¹ * (A_i0 ε)⁻¹ * J0_i ε)
          = (MF_p ε)⁻¹ * A_ip ε * (MF_i ε * (MF_i ε)⁻¹) * ((A_i0 ε)⁻¹ * J0_i ε) := by simp only [Matrix.mul_assoc]
        _ = (MF_p ε)⁻¹ * A_ip ε * ((A_i0 ε)⁻¹ * J0_i ε) := by rw [hmul, Matrix.mul_one]
    exact congrFun (congrFun h1 q) r
  have hL_rew : (fun ε => match R.lift.raw ε with | (_, _, ψ, _, _, _, G, _, _, _, _) => (bundleToPhysical ε j (ψ i j z) * G i j z) q r) =
      fun ε => (((MF_j ε)⁻¹ * (A_j0 ε)⁻¹) * (J0_j ε * G_src ε)) q r := funext fun ε => by
    dsimp only [bundleToPhysical, G_src, MF_j, A_j0, J0_j, w_j, y_j, k_j, u_j0, φ, c_j]
    rcases R.lift.raw ε with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; simp [Matrix.mul_assoc]
  rw [hL_rew, c3b_jt_congr jetCalc N hR_simp]
  have hJG_eq : ∀ a b, jetTrunc N (fun ε => (J0_j ε * G_src ε) a b) = jetTrunc N (fun ε => (A_iτ ε * ((A_i0 ε)⁻¹ * J0_i ε)) a b) := fun a b => by
    have h1 := c3b_jt_mat_mul_congr jetCalc N hJ0j_an hJτi_an hG_an hUiτ_an hJ0j_eq_Jτi (hUi_G j hz) a b
    have h2 := hJU_eq a b
    have hassoc : (fun ε => (A_iτ ε * (A_i0 ε)⁻¹ * J0_i ε) a b) = fun ε => (A_iτ ε * ((A_i0 ε)⁻¹ * J0_i ε)) a b := funext fun ε => by simp [Matrix.mul_assoc]
    exact h1.trans (h2.trans (congrArg (jetTrunc N) hassoc))
  have hAi0inv_J0i := c3b_analyticAt_matMul hAi0inv_an hJ0i_an
  have hAj0inv_Aiτ := c3b_analyticAt_matMul hAj0inv_an hAiτ_an
  have hstep1 := c3b_jt_mat_mul_congr jetCalc N
    (c3b_analyticAt_matMul hMFjinv_an hAj0inv_an) (c3b_analyticAt_matMul hMFjinv_an hAj0inv_an)
    (c3b_analyticAt_matMul hJ0j_an hG_an) (c3b_analyticAt_matMul hAiτ_an hAi0inv_J0i)
    (fun _ _ => rfl) hJG_eq q r
  have hassoc3 : (fun ε => (((MF_j ε)⁻¹ * (A_j0 ε)⁻¹) * (A_iτ ε * ((A_i0 ε)⁻¹ * J0_i ε))) q r) =
      fun ε => (((MF_j ε)⁻¹ * ((A_j0 ε)⁻¹ * A_iτ ε)) * ((A_i0 ε)⁻¹ * J0_i ε)) q r := funext fun ε => by simp only [Matrix.mul_assoc]
  rw [hstep1, hassoc3]
  exact c3b_jt_mat_mul_congr jetCalc N
    (c3b_analyticAt_matMul hMFjinv_an hAj0inv_Aiτ) (c3b_analyticAt_matMul hMFpinv_an hAip_an)
    hAi0inv_J0i hAi0inv_J0i
    (fun a b => c3b_jt_mat_mul_congr jetCalc N hMFjinv_an hMFpinv_an hAj0inv_Aiτ hAip_an hMFj_eq_p hcoc_eq a b)
    (fun _ _ => rfl) q r

/-! ### Part 5: Final assembly `S_5_9_finite_physical_transport_v1_v1` -/

theorem S_5_9_finite_physical_transport_v1_v1
    (c2 : T_5_9_isometry_geodesic_tractor_v1)
    (flowReparam : T_4_2_flow_reparam)
    (trFrameMatThm : T_4_2_tractor_frame_matrix)
    (trLin : T_4_2_tractor_linear)
    (trCocycle : T_4_2_tractor_transport_cocycle)
    (trPar : T_4_2_tractor_transport_parallel)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compInv : T_6_2_compact_parameter_inverse)
    (compCong : T_6_jet_multivariate_comp_congruent) :
    T_5_9_finite_physical_transport_v1 := by
  intro N Λ P C D R η ρ₀ R_hit T_hit ρg Kg Tg δ_big R_big δ_sm R_sm rPt ρ_ray
    g_off fromNormal toNormal rawGeodesic F_hit γ_hit A_tr
    physicalHitTime chartToPhysical chartToSource projectedVelocityScale affineSlope affineOrigin
    hP hC hR hAn hMul hSel hAff
    hη hRhit _ hRρ hρg hDKg h1Tg hDρ₀ _ _ _ hρray hρT
    _ hδlt _ hRlt hR2 hChart _ hBig hRayGeo hHit0 hDens0
    hg_off_an htoNormal_an hF_hit_an hγ_hit_an hA_tr_an hg_off_0 hF_hit_0 hγ_hit_0 hHitFlow
    hRawGeo hFromTo hZero0 hFderiv0 hFields hOvPhys hSingle
  let bundleToPhysical : ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ := fun ε i w =>
    (trFrameMat (F_hit ε (hitBase (P.physicalChart i) (chartToPhysical ε i w))))⁻¹ *
      (A_tr ε (hitBase (P.physicalChart i) (chartToPhysical ε i w))
        (canonDir (F_hit ε) (P.physicalChart i) (chartToPhysical ε i w))
        (affineOrigin ε i w))⁻¹ *
      trFrameMat (p59FderivMatrix (toNormal ε) (R.lift.rayPoint ε i w 0))
  refine ⟨bundleToPhysical, ?_⟩
  dsimp only [IsFinitePhysicalRayTransport]
  refine ⟨?_, ⟨ρg, Kg, Tg, hρg, hDKg, h1Tg, hRawGeo, hFromTo, hZero0, hFderiv0⟩, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hη] with ε hε
    exact ⟨(hHitFlow ε hε).2.2.1, (hHitFlow ε hε).2.2.2.1, (hHitFlow ε hε).2.2.2.2⟩
  · intro x hx a b
    exact c3b_jt_congr jetCalc N (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hη)
      fun ε hε => ((hHitFlow ε hε).2.1 x (Metric.ball_subset_ball hDρ₀ hx) a b).symm)
  · exact hOvPhys
  · intro i j z hz q r
    exact c3b_overlap_bundle c2 flowReparam trCocycle jetCalc compInv compCong
      hP hC hR hAn hMul hSel hAff hη hRhit hRρ hρray hρT hδlt hRlt hR2
      hChart hBig hRayGeo hHit0 hDens0 hg_off_an htoNormal_an hF_hit_an hγ_hit_an hA_tr_an hg_off_0 hF_hit_0 hγ_hit_0 hHitFlow
      (fun i' w hw => let h := hFields i' w hw
        ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩)
      hOvPhys (fun i' z' hz' => let h := hSingle i' z' hz'; ⟨h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩) hz q r
  · intro i z hz
    have hS := hSingle i z hz; have hF := hFields i z (hChart i hz)
    have hTr := c3b_single_chart_tractor c2 trFrameMatThm trLin trPar jetCalc compCong
      hP hAn hSel hη hRρ hρray hρT hδlt hRlt hR2 hChart hBig (fun i' z' hz' => (hRayGeo i' z' hz').1)
      hg_off_an htoNormal_an hF_hit_an hγ_hit_an hA_tr_an hg_off_0 hF_hit_0
      (fun ε hε => ⟨(hHitFlow ε hε).1, (hHitFlow ε hε).2.1, (hHitFlow ε hε).2.2.1, (hHitFlow ε hε).2.2.2.1⟩) hz
      (c3b_slice_eps hF.1) hF.2.2.2.2.2.1 (fun q => c3b_slice_eps (hF.2.1 q)) hF.2.2.2.2.2.2.1
      (c3b_slice_eps hF.2.2.2.1) (c3b_slice_eps hF.2.2.2.2.1) hF.2.2.2.2.2.2.2.2.2
      hS.2.2.2.1 (hS.2.2.2.2.2.2.2.2.2.2 0 (Metric.mem_ball_self hρray))
    exact ⟨hTr.1, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1, hTr.2.1, hTr.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
