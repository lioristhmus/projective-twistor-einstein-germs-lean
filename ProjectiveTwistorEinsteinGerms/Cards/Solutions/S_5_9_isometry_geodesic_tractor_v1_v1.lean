module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_isometry_geodesic_tractor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_bundle_transport_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualLCTransformation
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_5_9_isometry_geodesic_tractor_v1` (Block I-C Card C2)

Proves all four geometric transport bridges:
1. Exact pointwise isometry pushforward of velocity, Levi-Civita geodesic acceleration,
   `trFormMatAt`, and `trConn` via `ActualLCTransformation.LC_coordinate_formula`;
2. Modulo-`ε^(N+1)` conformal null-geodesic pushforward and induction-on-order ODE uniqueness;
3. Modulo-`ε^(N+1)` tractor parallel-transport intertwining via `(A_tr)⁻¹` product rule and
   `T_5_4_strict_bundle_transport_cocycle_v1.1`;
4. Flat-limit Moser identity on all of `D.chart i` via entire identity theorem and nondegeneracy
   of `d(k5AlphaCLM)` on `ker(k5AlphaCLM)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualCoordinateCalculus
open ActualSpinTaylor (coordPartial_eq_fderiv)
open scoped Topology BigOperators

/-! ### Part 1: Elementary calculus, analyticity & matrix helpers -/

private theorem c2_p59FderivMatrix_eq_jacobian (χ : MPt → MPt) (x : MPt) :
    p59FderivMatrix χ x = jacobian χ x := by
  ext a b; rfl

private theorem c2_dotProduct_mulVec_adj {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    dotProduct (A.mulVec x) y = dotProduct x (A.transpose.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem c2_metricPair_pullback {ι : Type*} [Fintype ι]
    (J M : Matrix ι ι ℂ) (u v : ι → ℂ) :
    dotProduct (J.mulVec u) (M.mulVec (J.mulVec v)) =
      dotProduct u ((J.transpose * M * J).mulVec v) := by
  rw [c2_dotProduct_mulVec_adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem c2_hasDerivAt_pi {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ}
    (hf : HasDerivAt f f' t) (a : ι) :
    HasDerivAt (fun s => f s a) (f' a) t :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) a).hasFDerivAt.comp_hasDerivAt t hf

private theorem c2_deriv_comp_curve {χ : MPt → MPt} {x : ℂ → MPt} {t : ℂ}
    (hχ : DifferentiableAt ℂ χ (x t)) (hx : DifferentiableAt ℂ x t) :
    HasDerivAt (fun s => χ (x s)) ((p59FderivMatrix χ (x t)).mulVec (deriv x t)) t := by
  have hd := hχ.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  refine hd.congr_deriv ?_
  have hsum : deriv x t = ∑ b : Index, deriv x t b • (Pi.single b (1 : ℂ) : MPt) := by
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  funext a
  conv_lhs => rw [hsum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p59FderivMatrix,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

private theorem c2_chain_scalar_curve {f : MPt → ℂ} {x : ℂ → MPt} {t : ℂ}
    (hf : DifferentiableAt ℂ f (x t)) (hx : DifferentiableAt ℂ x t) :
    HasDerivAt (fun s => f (x s)) (∑ a : Index, coordPartial a f (x t) * deriv x t a) t := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  refine hd.congr_deriv ?_
  rw [clm_apply_coordinate_sum (fderiv ℂ f (x t)) (deriv x t)]
  exact Finset.sum_congr rfl fun a _ => by rw [coordPartial_eq_fderiv f (x t) hf a]

private theorem c2_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : AnalyticAt ℂ g y) (hf : AnalyticAt ℂ f x) (hy : f x = y := by rfl) :
    AnalyticAt ℂ (fun u => g (f u)) x :=
  (hy ▸ hg).comp hf

private theorem c2_slice_eps {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ × E → F} {x : E} (hf : AnalyticAt ℂ f (0, x)) :
    AnalyticAt ℂ (fun ε => f (ε, x)) 0 :=
  c2_comp hf (analyticAt_id.prod analyticAt_const)

private theorem c2_slice_snd {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E₁ × E₂ → F} {q : E₁} {y : E₂} (hf : AnalyticAt ℂ f (q, y)) :
    AnalyticAt ℂ (fun s => f (q, s)) y :=
  c2_comp hf (analyticAt_const.prod analyticAt_id)

private theorem c2_jt_congr (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc N f = jetTrunc N g :=
  jetCalc.1.2.1 N h

private theorem c2_jt_zero (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ) :
    jetTrunc N (fun _ => (0 : ℂ)) = 0 :=
  jetCalc.1.2.2.2.1 N

private theorem c2_jt_one (jetCalc : T_5_ft14_step_jet_calculus_v1) (N : ℕ) :
    jetTrunc N (fun _ => (1 : ℂ)) = 1 :=
  jetCalc.1.2.2.2.2.1 N

private theorem c2_jt_add (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε + g ε) = jetTrunc N f + jetTrunc N g :=
  jetCalc.1.2.2.2.2.2.1 N hf hg

private theorem c2_jt_mul (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε * g ε) = jetTrunc N f * jetTrunc N g :=
  jetCalc.1.2.2.2.2.2.2.1 N hf hg

private theorem c2_jt_neg (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    jetTrunc N (fun ε => -f ε) = -jetTrunc N f :=
  jetCalc.1.2.2.2.2.2.2.2.1 N hf

private theorem c2_jt_sub (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g :=
  jetCalc.1.2.2.2.2.2.2.2.2.1 N hf hg

private theorem c2_jt_sum (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} (N : ℕ) (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    jetTrunc N (fun ε => ∑ i ∈ s, f i ε) = ∑ i ∈ s, jetTrunc N (f i) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.1 N s f hf

private theorem c2_jt_inv_mul (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 ≠ 0) :
    jetTrunc N (fun ε => (f ε)⁻¹) * jetTrunc N f = 1 ∧
    jetTrunc N f * jetTrunc N (fun ε => (f ε)⁻¹) = 1 :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.1 N hf hf0

private theorem c2_jt_inv_congr (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf0 : f 0 ≠ 0) (heq : jetTrunc N f = jetTrunc N g) :
    jetTrunc N (fun ε => (f ε)⁻¹) = jetTrunc N (fun ε => (g ε)⁻¹) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.1 N hf hg hf0 heq

private theorem c2_jt_div (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 ≠ 0) :
    jetTrunc N (fun ε => f ε / g ε) = jetTrunc N f * jetTrunc N (fun ε => (g ε)⁻¹) :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.1 N hf hg hg0

private theorem c2_jt_eq_iff (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) (f g : ℂ → ℂ) :
    jetTrunc N f = jetTrunc N g ↔ ∀ k ≤ N, ampTaylorCoeff f k = ampTaylorCoeff g k :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N f g

private theorem c2_jt_eq_zero_iff (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) (f : ℂ → ℂ) :
    jetTrunc N f = 0 ↔ ∀ k ≤ N, ampTaylorCoeff f k = 0 :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 N f

private theorem c2_jt_mul_step_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (k : ℕ) {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (ha0 : a 0 = 0) (hb0 : jetTrunc k b = 0) :
    jetTrunc (k + 1) (fun ε => a ε * b ε) = 0 :=
  jetCalc.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 k ha hb ha0 hb0

private theorem c2_jt_hasDerivAt_pi (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ}
    (hf : ∀ i, HasDerivAt (fun s => f s i) (f' i) t) : HasDerivAt f f' t :=
  jetCalc.2.1.1 hf

private theorem c2_jt_param_deriv (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {f : ℂ × ℂ → ℂ} {t₀ : ℂ} (hf : AnalyticAt ℂ f (0, t₀)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (fun u => f (p.1, u)) p.2) (0, t₀) :=
  jetCalc.2.1.2.1 hf

private theorem c2_jt_param_taylor_deriv (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {F : ℂ × ℂ → ℂ} {t₀ : ℂ} (hF : AnalyticAt ℂ F (0, t₀)) (k : ℕ) :
    deriv (fun u => ampTaylorCoeff (fun ε => F (ε, u)) k) t₀ =
      ampTaylorCoeff (fun ε => deriv (fun u => F (ε, u)) t₀) k :=
  (jetCalc.2.1.2.2.1 hF k).2

private theorem c2_jt_deriv_congr (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) {f g : ℂ × ℂ → ℂ} {t₀ : ℂ}
    (hf : AnalyticAt ℂ f (0, t₀)) (hg : AnalyticAt ℂ g (0, t₀))
    (heq : ∀ᶠ t in 𝓝 t₀, jetTrunc N (fun ε => f (ε, t)) = jetTrunc N (fun ε => g (ε, t))) :
    jetTrunc N (fun ε => deriv (fun u => f (ε, u)) t₀) =
      jetTrunc N (fun ε => deriv (fun u => g (ε, u)) t₀) :=
  jetCalc.2.1.2.2.2.1 N hf hg heq

private theorem c2_jt_eq_const_ball (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : ∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ f z)
    (h0 : ∀ z ∈ ball (0 : ℂ) r, deriv f z = 0) :
    ∀ z ∈ ball (0 : ℂ) r, f z = f 0 :=
  jetCalc.2.1.2.2.2.2.1 hr hd h0

private theorem c2_jt_fderiv_zero (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] (N : ℕ) (H : ℂ × (ι → ℂ) → ℂ) (x₀ : ι → ℂ)
    (hH : AnalyticAt ℂ H (0, x₀))
    (h0 : ∀ᶠ y in 𝓝 x₀, jetTrunc N (fun ε => H (ε, y)) = 0) (v : ι → ℂ) :
    ∀ᶠ y in 𝓝 x₀, jetTrunc N (fun ε => fderiv ℂ H (ε, y) (0, v)) = 0 :=
  jetCalc.2.1.2.2.2.2.2.2.1 N H x₀ hH h0 v

private theorem c2_jt_step_up (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (F : ℂ × (ι → ℂ) → ℂ) (y₁ y₂ : ℂ → ι → ℂ)
    (hF : AnalyticAt ℂ F (0, y₁ 0))
    (hy₁ : ∀ i, AnalyticAt ℂ (fun ε => y₁ ε i) 0)
    (hy₂ : ∀ i, AnalyticAt ℂ (fun ε => y₂ ε i) 0)
    (hconst : ∀ᶠ y in 𝓝 (y₁ 0), F (0, y) = F (0, y₁ 0))
    (hmod : jetTruncVec k y₁ = jetTruncVec k y₂) :
    jetTrunc (k + 1) (fun ε => F (ε, y₁ ε)) = jetTrunc (k + 1) (fun ε => F (ε, y₂ ε)) :=
  jetCalc.2.1.2.2.2.2.2.2.2.2.2.1 k F y₁ y₂ hF hy₁ hy₂ hconst hmod


private theorem c2_param_coordPartial_analyticAt {F : ℂ × MPt → ℂ} {p₀ : ℂ × MPt}
    (hF : AnalyticAt ℂ F p₀) (a : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => coordPartial a (fun y => F (p.1, y)) p.2) p₀ := by
  let ev : (ℂ × MPt →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : MPt))
  have hlin : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ F p ((0 : ℂ), Pi.single a (1 : ℂ))) p₀ :=
    c2_comp (ev.analyticAt _) hF.fderiv
  refine hlin.congr ?_
  filter_upwards [hF.eventually_analyticAt] with p hp
  have hcomp : HasFDerivAt (fun y => F (p.1, y))
      ((fderiv ℂ F p).comp ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ MPt))) p.2 :=
    hp.differentiableAt.hasFDerivAt.comp p.2 ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [coordPartial_eq_fderiv _ p.2 hcomp.differentiableAt a, hcomp.fderiv]
  rfl

private theorem c2_param_deriv_pi_analyticAt (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {ι : Type} [Fintype ι] {x : ℂ → ℂ → ι → ℂ} {t₀ : ℂ}
    (hx : ∀ a : ι, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t₀)) (a : ι) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 a) (0, t₀) := by
  refine (c2_jt_param_deriv jetCalc (hx a)).congr ?_
  have hev : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, t₀), ∀ c : ι, AnalyticAt ℂ (fun u => x v.1 u c) v.2 := by
    rw [Filter.eventually_all]; intro c
    exact (hx c).eventually_analyticAt.mono fun v hv => c2_slice_snd hv
  exact hev.mono fun v hv =>
    (congrFun (c2_jt_hasDerivAt_pi jetCalc fun c => (hv c).differentiableAt.hasDerivAt).deriv a).symm

private theorem c2_param_connection_analyticAt {g : ℂ → MetricField} {y₀ : MPt}
    (hg : ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => g v.1 v.2 a b) (0, y₀))
    (hdet : (g 0 y₀).det ≠ 0) (a b m : Index) :
    AnalyticAt ℂ (fun v : ℂ × MPt =>
      connection (g v.1) (ordinaryMetricInverse (g v.1)) v.2 a b m) (0, y₀) := by
  have hinv : ∀ p q : Index, AnalyticAt ℂ (fun v : ℂ × MPt => (g v.1 v.2)⁻¹ p q) (0, y₀) :=
    fun p q => AnalyticMatrixInverse.analyticAt_inverse_component (fun v : ℂ × MPt => g v.1 v.2) hg hdet p q
  simp only [connection, Matrix.mulVec, dotProduct, ordinaryMetricInverse, lowerConnection, metricFirst]
  exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
    (hinv m n).fun_mul
      ((((c2_param_coordPartial_analyticAt (hg b n) a).fun_add
        (c2_param_coordPartial_analyticAt (hg a n) b)).fun_sub
        (c2_param_coordPartial_analyticAt (hg a b) n)).div_const)

private theorem c2_comp_id_prod {F : ℂ × MPt → ℂ} {x : ℂ → MPt}
    (hF : AnalyticAt ℂ F (0, x 0)) (hx : AnalyticAt ℂ x 0) :
    AnalyticAt ℂ (fun ε => F (ε, x ε)) 0 :=
  c2_comp hF ((analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).prod hx)

private theorem c2_jt_christoffel_congr (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (N : ℕ) (Γ₁ Γ₂ : Index → Index → ℂ → ℂ) (v₁ v₂ : ℂ → MPt)
    (hΓ₁ : ∀ a b, AnalyticAt ℂ (Γ₁ a b) 0) (hΓ₂ : ∀ a b, AnalyticAt ℂ (Γ₂ a b) 0)
    (hv₁ : ∀ a, AnalyticAt ℂ (fun ε => v₁ ε a) 0) (hv₂ : ∀ a, AnalyticAt ℂ (fun ε => v₂ ε a) 0)
    (hterm : ∀ a b, jetTrunc N (fun ε => Γ₁ a b ε * v₁ ε a * v₁ ε b) =
      jetTrunc N (fun ε => Γ₂ a b ε * v₂ ε a * v₂ ε b)) :
    jetTrunc N (fun ε => ∑ a : Index, ∑ b : Index, Γ₁ a b ε * v₁ ε a * v₁ ε b) =
      jetTrunc N (fun ε => ∑ a : Index, ∑ b : Index, Γ₂ a b ε * v₂ ε a * v₂ ε b) := by
  rw [c2_jt_sum jetCalc N Finset.univ _ (fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((hΓ₁ a b).fun_mul (hv₁ a)).fun_mul (hv₁ b)),
    c2_jt_sum jetCalc N Finset.univ _ (fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((hΓ₂ a b).fun_mul (hv₂ a)).fun_mul (hv₂ b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [c2_jt_sum jetCalc N Finset.univ _ (fun b _ => ((hΓ₁ a b).fun_mul (hv₁ a)).fun_mul (hv₁ b)),
    c2_jt_sum jetCalc N Finset.univ _ (fun b _ => ((hΓ₂ a b).fun_mul (hv₂ a)).fun_mul (hv₂ b))]
  exact Finset.sum_congr rfl fun b _ => hterm a b

private theorem c2_trFrameMat_mul (trLin : T_4_2_tractor_linear)
    (A B : Matrix Index Index ℂ) :
    trFrameMat A * trFrameMat B = trFrameMat (A * B) := by
  ext l k
  have hmul : ∀ u : Fin 6 → ℂ, (trFrameMat A).mulVec ((trFrameMat B).mulVec u) =
      (trFrameMat (A * B)).mulVec u := fun u => by
    rw [trLin.2.2.1, trLin.2.2.1, trLin.2.2.1]
    have hmu : trMu (trFrame B u) = B.mulVec (trMu u) := by
      funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
    funext r
    fin_cases r
    · rfl
    · change (A.mulVec (trMu (trFrame B u))) (trUnIdx 1) = ((A * B).mulVec (trMu u)) (trUnIdx 1)
      rw [hmu, Matrix.mulVec_mulVec]
    · change (A.mulVec (trMu (trFrame B u))) (trUnIdx 2) = ((A * B).mulVec (trMu u)) (trUnIdx 2)
      rw [hmu, Matrix.mulVec_mulVec]
    · change (A.mulVec (trMu (trFrame B u))) (trUnIdx 3) = ((A * B).mulVec (trMu u)) (trUnIdx 3)
      rw [hmu, Matrix.mulVec_mulVec]
    · change (A.mulVec (trMu (trFrame B u))) (trUnIdx 4) = ((A * B).mulVec (trMu u)) (trUnIdx 4)
      rw [hmu, Matrix.mulVec_mulVec]
    · rfl
  have h3 := congrFun (hmul (Pi.single k 1)) l
  rw [Matrix.mulVec_mulVec] at h3
  simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h3

private theorem c2_trFrameMat_one : trFrameMat (1 : Matrix Index Index ℂ) = 1 := by
  ext l k
  simp only [trFrameMat, Matrix.of_apply, trFrame, trVec, trMu, Matrix.one_mulVec, Matrix.one_apply]
  fin_cases l <;> fin_cases k <;> simp [trIdx, trUnIdx]

private theorem c2_trFrameMat_det_ne_zero (trLin : T_4_2_tractor_linear)
    {J : Matrix Index Index ℂ} (hJ : J.det ≠ 0) :
    (trFrameMat J).det ≠ 0 := by
  have h1 : trFrameMat J * trFrameMat J⁻¹ = 1 := by
    rw [c2_trFrameMat_mul trLin, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.2 hJ), c2_trFrameMat_one]
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

private theorem c2_trFormMatAt_pullback (trLin : T_4_2_tractor_linear)
    (M J : Matrix Index Index ℂ) :
    (trFrameMat J).transpose * trFormMatAt M * trFrameMat J =
      trFormMatAt (J.transpose * M * J) := by
  ext l k
  have hl : ((trFrameMat J).transpose * trFormMatAt M * trFrameMat J) l k =
      bundleForm (trFormMatAt M) ((trFrameMat J).mulVec (Pi.single l 1))
        ((trFrameMat J).mulVec (Pi.single k 1)) := by
    unfold bundleForm
    rw [c2_metricPair_pullback]
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hl, trLin.2.1, trLin.2.2.1, trLin.2.2.1]
  show trFormAt M (trFrame J (Pi.single l 1)) (trFrame J (Pi.single k 1)) =
    trFormAt (J.transpose * M * J) (Pi.single l 1) (Pi.single k 1)
  have hmu : ∀ u : Fin 6 → ℂ, trMu (trFrame J u) = J.mulVec (trMu u) := fun u => by
    funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  have h0 : ∀ u : Fin 6 → ℂ, trFrame J u 0 = u 0 := fun _ => rfl
  have h5 : ∀ u : Fin 6 → ℂ, trFrame J u 5 = u 5 := fun _ => rfl
  simp only [trFormAt, h0, h5, hmu]
  congr 1
  exact c2_metricPair_pullback J M (trMu (Pi.single l 1)) (trMu (Pi.single k 1))

private theorem c2_flat_det_ne_zero : (FixedTangent.metric : Matrix Index Index ℂ).det ≠ 0 := by
  have hinv : FixedTangent.metric * FixedTangent.metric = 1 := by
    ext a b; rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [FixedTangent.metric, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, epsilonLower]
  intro h0
  have h1 := congrArg Matrix.det hinv
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-! ### Part 2: Clause (1) — Exact pointwise isometry pushforward -/

private theorem c2_connection_congr_nhds {g₁ g₂ : MetricField} {x : MPt}
    (h : ∀ᶠ y in 𝓝 x, ∀ a b : Index, g₁ y a b = g₂ y a b) (a b m : Index) :
    connection g₁ (ordinaryMetricInverse g₁) x a b m =
      connection g₂ (ordinaryMetricInverse g₂) x a b m := by
  have hx : g₁ x = g₂ x := Matrix.ext fun i j => h.self_of_nhds i j
  have hinv : ordinaryMetricInverse g₁ x = ordinaryMetricInverse g₂ x := by
    simp only [ordinaryMetricInverse, hx]
  have hfirst : metricFirst g₁ x = metricFirst g₂ x := by
    funext p q r
    exact coordPartial_congr (h.mono fun y hy => hy q r) p
  simp only [connection, hinv, hfirst]

private theorem c2_isometry_pushforward (trLin : T_4_2_tractor_linear)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (Λ : ℂ) (g_off g_raw : MetricField) (χ : MPt → MPt) (x : ℂ → MPt) (t : ℂ)
    (hχ : AnalyticAt ℂ χ (x t))
    (hg : ∀ p q : Index, AnalyticAt ℂ (fun y => g_off y p q) (χ (x t)))
    (hsym : ∀ᶠ y in 𝓝 (χ (x t)), ∀ p q : Index, g_off y p q = g_off y q p)
    (hpb : ∀ᶠ y in 𝓝 (x t), ∀ a b : Index, g_raw y a b = pullback χ g_off y a b)
    (hdet : (g_raw (x t)).det ≠ 0)
    (hx : AnalyticAt ℂ x t) :
    HasDerivAt (fun s => χ (x s)) ((p59FderivMatrix χ (x t)).mulVec (deriv x t)) t ∧
    (deriv (deriv (fun s => χ (x s))) t +
        christoffelAction g_off (χ (x t)) (deriv (fun s => χ (x s)) t) (deriv (fun s => χ (x s)) t) =
      (p59FderivMatrix χ (x t)).mulVec
        (deriv (deriv x) t + christoffelAction g_raw (x t) (deriv x t) (deriv x t))) ∧
    ((trFrameMat (p59FderivMatrix χ (x t))).transpose * trFormMatAt (g_off (χ (x t))) *
        trFrameMat (p59FderivMatrix χ (x t)) = trFormMatAt (g_raw (x t))) ∧
    (trFrameMat (p59FderivMatrix χ (x t))).det ≠ 0 ∧
    ∀ (u : ℂ → Fin 6 → ℂ) (u' : Fin 6 → ℂ),
      HasDerivAt u u' t →
      HasDerivAt (fun s => (trFrameMat (p59FderivMatrix χ (x s))).mulVec (u s))
        ((trFrameMat (p59FderivMatrix χ (x t))).mulVec
            (u' + trConn Λ g_raw (x t) (deriv x t) (u t)) -
          trConn Λ g_off (χ (x t)) (deriv (fun s => χ (x s)) t)
            ((trFrameMat (p59FderivMatrix χ (x t))).mulVec (u t))) t := by
  have hpb_eq : g_raw (x t) = pullback χ g_off (x t) := Matrix.ext fun a b => hpb.self_of_nhds a b
  have hdet_pb : (pullback χ g_off (x t)).det ≠ 0 := by rwa [← hpb_eq]
  have hdetJ : (jacobian χ (x t)).det ≠ 0 := (ActualLCTransformation.pullback_det_factors χ g_off (x t) hdet_pb).1
  have hJ_eq : p59FderivMatrix χ (x t) = jacobian χ (x t) := c2_p59FderivMatrix_eq_jacobian χ (x t)
  have hy_deriv : HasDerivAt (fun s => χ (x s)) ((p59FderivMatrix χ (x t)).mulVec (deriv x t)) t :=
    c2_deriv_comp_curve hχ.differentiableAt hx.differentiableAt
  have hy_deriv_eq : deriv (fun s => χ (x s)) t = (p59FderivMatrix χ (x t)).mulVec (deriv x t) :=
    hy_deriv.deriv
  have hJ_mul_deriv : ∀ (v : ℂ → MPt) (v' : MPt), HasDerivAt v v' t →
      HasDerivAt (fun s => (p59FderivMatrix χ (x s)).mulVec (v s))
        (fun p => ((p59FderivMatrix χ (x t)).mulVec v') p +
          ∑ a : Index, ∑ b : Index, coordPartial a (fun y => jacobian χ y p b) (x t) *
            deriv x t a * v t b) t := by
    intro v v' hv
    refine c2_jt_hasDerivAt_pi jetCalc fun p => ?_
    have hcomp : ∀ b : Index, HasDerivAt (fun s => jacobian χ (x s) p b * v s b)
        ((∑ a : Index, coordPartial a (fun y => jacobian χ y p b) (x t) * deriv x t a) * v t b +
          jacobian χ (x t) p b * v' b) t := fun b =>
      (c2_chain_scalar_curve (jacobian_analytic_at χ (x t) hχ p b).differentiableAt
        hx.differentiableAt).mul (c2_hasDerivAt_pi hv b)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hcomp b
    have hfun : (fun s => ∑ b : Index, jacobian χ (x s) p b * v s b) =
        fun s => (p59FderivMatrix χ (x s)).mulVec (v s) p :=
      funext fun s => by rw [c2_p59FderivMatrix_eq_jacobian]; rfl
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    rw [Finset.sum_add_distrib, add_comm]
    refine congrArg₂ (· + ·) (by rw [hJ_eq]; rfl) ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hLC_contract : ∀ (v w : MPt) (p : Index),
      (p59FderivMatrix χ (x t)).mulVec (christoffelAction g_raw (x t) v w) p =
        (∑ a : Index, ∑ b : Index, coordPartial a (fun y => jacobian χ y p b) (x t) * v a * w b) +
        christoffelAction g_off (χ (x t)) ((p59FderivMatrix χ (x t)).mulVec v)
          ((p59FderivMatrix χ (x t)).mulVec w) p := by
    intro v w p
    have hconn : ∀ a b m : Index,
        connection g_raw (ordinaryMetricInverse g_raw) (x t) a b m =
          connection (pullback χ g_off) (fun y => (pullback χ g_off y)⁻¹) (x t) a b m :=
      fun a b m => c2_connection_congr_nhds hpb a b m
    calc (p59FderivMatrix χ (x t)).mulVec (christoffelAction g_raw (x t) v w) p
        = ∑ m : Index, jacobian χ (x t) p m *
            ∑ a : Index, ∑ b : Index,
              connection (pullback χ g_off) (fun y => (pullback χ g_off y)⁻¹) (x t) a b m * v a * w b := by
          simp only [hJ_eq, Matrix.mulVec, dotProduct, christoffelAction, hconn]
      _ = ∑ a : Index, ∑ b : Index,
            (∑ m : Index, jacobian χ (x t) p m *
              connection (pullback χ g_off) (fun y => (pullback χ g_off y)⁻¹) (x t) a b m) * v a * w b := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
      _ = ∑ a : Index, ∑ b : Index,
            (coordPartial a (fun y => jacobian χ y p b) (x t) +
              ∑ r : Index, ∑ q : Index,
                connection g_off (ordinaryMetricInverse g_off) (χ (x t)) q r p *
                  jacobian χ (x t) q a * jacobian χ (x t) r b) * v a * w b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [ActualLCTransformation.LC_coordinate_formula χ g_off (x t) hχ hg hsym hdet_pb a p b]
      _ = (∑ a : Index, ∑ b : Index, coordPartial a (fun y => jacobian χ y p b) (x t) * v a * w b) +
            ∑ q : Index, ∑ r : Index,
              connection g_off (ordinaryMetricInverse g_off) (χ (x t)) q r p *
                ((p59FderivMatrix χ (x t)).mulVec v q) * ((p59FderivMatrix χ (x t)).mulVec w r) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          have hlhs : ∑ a : Index, ∑ b : Index,
                (∑ r : Index, ∑ q : Index,
                  connection g_off (ordinaryMetricInverse g_off) (χ (x t)) q r p *
                    jacobian χ (x t) q a * jacobian χ (x t) r b) * v a * w b =
              ∑ q : Index, ∑ r : Index, ∑ a : Index, ∑ b : Index,
                connection g_off (ordinaryMetricInverse g_off) (χ (x t)) q r p *
                  (jacobian χ (x t) q a * v a) * (jacobian χ (x t) r b * w b) := by
            simp_rw [Finset.sum_mul]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext r; arg 2; ext a; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [hlhs]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
          simp only [hJ_eq, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
      _ = _ := rfl
  have hgeo : deriv (deriv (fun s => χ (x s))) t +
      christoffelAction g_off (χ (x t)) (deriv (fun s => χ (x s)) t) (deriv (fun s => χ (x s)) t) =
      (p59FderivMatrix χ (x t)).mulVec
        (deriv (deriv x) t + christoffelAction g_raw (x t) (deriv x t) (deriv x t)) := by
    have hev_d : deriv (fun s => χ (x s)) =ᶠ[𝓝 t]
        fun s => (p59FderivMatrix χ (x s)).mulVec (deriv x s) := by
      filter_upwards [hx.continuousAt.eventually hχ.eventually_analyticAt, hx.eventually_analyticAt] with s hχs hxs
      exact (c2_deriv_comp_curve hχs.differentiableAt hxs.differentiableAt).deriv
    have hdx_d : HasDerivAt (deriv x) (deriv (deriv x) t) t := hx.deriv.differentiableAt.hasDerivAt
    have hd2 := (hJ_mul_deriv (deriv x) (deriv (deriv x) t) hdx_d).congr_of_eventuallyEq hev_d
    funext p
    simp only [Pi.add_apply, hd2.deriv, hy_deriv_eq, Matrix.mulVec_add, hLC_contract (deriv x t) (deriv x t) p]
    ring
  have hform : (trFrameMat (p59FderivMatrix χ (x t))).transpose * trFormMatAt (g_off (χ (x t))) *
      trFrameMat (p59FderivMatrix χ (x t)) = trFormMatAt (g_raw (x t)) := by
    rw [c2_trFormMatAt_pullback trLin, hpb_eq, hJ_eq]; rfl
  have hdetF : (trFrameMat (p59FderivMatrix χ (x t))).det ≠ 0 := by
    rw [hJ_eq]; exact c2_trFrameMat_det_ne_zero trLin hdetJ
  refine ⟨hy_deriv, hgeo, hform, hdetF, fun u u' hu => ?_⟩
  have hpair : ∀ w : MPt,
      metricPair (g_off (χ (x t))) ((p59FderivMatrix χ (x t)).mulVec (deriv x t))
        ((p59FderivMatrix χ (x t)).mulVec w) =
      metricPair (g_raw (x t)) (deriv x t) w := fun w => by
    have hp : g_raw (x t) = (p59FderivMatrix χ (x t)).transpose * g_off (χ (x t)) * p59FderivMatrix χ (x t) := by
      rw [hpb_eq, hJ_eq]; rfl
    rw [hp]
    exact c2_metricPair_pullback (p59FderivMatrix χ (x t)) (g_off (χ (x t))) (deriv x t) w
  have hmu_d : HasDerivAt (fun s => trMu (u s)) (trMu u') t :=
    c2_jt_hasDerivAt_pi jetCalc fun p => c2_hasDerivAt_pi hu (trIdx p)
  have hJmu_d := hJ_mul_deriv (fun s => trMu (u s)) (trMu u') hmu_d
  have h0_d : HasDerivAt (fun s => u s 0) (u' 0) t := c2_hasDerivAt_pi hu 0
  have h5_d : HasDerivAt (fun s => u s 5) (u' 5) t := c2_hasDerivAt_pi hu 5
  have hmu_eq : trMu ((trFrameMat (p59FderivMatrix χ (x t))).mulVec (u t)) =
      (p59FderivMatrix χ (x t)).mulVec (trMu (u t)) := by
    rw [trLin.2.2.1]; funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  have h0_eq : (trFrameMat (p59FderivMatrix χ (x t))).mulVec (u t) 0 = u t 0 := by rw [trLin.2.2.1]; rfl
  have h5_eq : (trFrameMat (p59FderivMatrix χ (x t))).mulVec (u t) 5 = u t 5 := by rw [trLin.2.2.1]; rfl
  have htr : trMu (u' + trConn Λ g_raw (x t) (deriv x t) (u t)) =
      trMu u' + (christoffelAction g_raw (x t) (deriv x t) (trMu (u t)) +
        ((Λ / 6) * u t 0 + u t 5) • deriv x t) := by
    funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  have hmid : ∀ (l : Fin 6) (p : Index), l ≠ 0 → l ≠ 5 → trUnIdx l = p →
      ((p59FderivMatrix χ (x t)).mulVec (trMu u')) p +
        (∑ a : Index, ∑ b : Index, coordPartial a (fun y => jacobian χ y p b) (x t) *
          deriv x t a * trMu (u t) b) =
      ((trFrameMat (p59FderivMatrix χ (x t))).mulVec (u' + trConn Λ g_raw (x t) (deriv x t) (u t)) -
        trConn Λ g_off (χ (x t)) (deriv (fun s => χ (x s)) t)
          ((trFrameMat (p59FderivMatrix χ (x t))).mulVec (u t))) l := by
    intro l p hl0 hl5 hlp
    rw [Pi.sub_apply, trLin.2.2.1]
    simp only [trFrame, trVec, hl0, hl5, ↓reduceIte, hlp, htr, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [trConn, trVec, hl0, hl5, ↓reduceIte, hlp, hy_deriv_eq, hmu_eq, h0_eq, h5_eq,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hLC_contract (deriv x t) (trMu (u t)) p]
    ring
  refine c2_jt_hasDerivAt_pi jetCalc fun l => ?_
  have hl_fun : (fun s => (trFrameMat (p59FderivMatrix χ (x s))).mulVec (u s) l) =
      fun s => trFrame (p59FderivMatrix χ (x s)) (u s) l := funext fun s => by rw [trLin.2.2.1]
  rw [hl_fun]
  fin_cases l
  · refine h0_d.congr_deriv ?_
    rw [Pi.sub_apply, trLin.2.2.1]
    show u' 0 = (u' 0 + -metricPair (g_raw (x t)) (deriv x t) (trMu (u t))) -
      (-metricPair (g_off (χ (x t))) (deriv (fun s => χ (x s)) t)
        (trMu ((trFrameMat (p59FderivMatrix χ (x t))).mulVec (u t))))
    rw [hy_deriv_eq, hmu_eq, hpair]; ring
  · exact (c2_hasDerivAt_pi hJmu_d (0, 0)).congr_deriv (hmid 1 (0, 0) (by decide) (by decide) rfl)
  · exact (c2_hasDerivAt_pi hJmu_d (0, 1)).congr_deriv (hmid 2 (0, 1) (by decide) (by decide) rfl)
  · exact (c2_hasDerivAt_pi hJmu_d (1, 0)).congr_deriv (hmid 3 (1, 0) (by decide) (by decide) rfl)
  · exact (c2_hasDerivAt_pi hJmu_d (1, 1)).congr_deriv (hmid 4 (1, 1) (by decide) (by decide) rfl)
  · refine h5_d.congr_deriv ?_
    rw [Pi.sub_apply, trLin.2.2.1]
    show u' 5 = (u' 5 + -(Λ / 6) * metricPair (g_raw (x t)) (deriv x t) (trMu (u t))) -
      (-(Λ / 6) * metricPair (g_off (χ (x t))) (deriv (fun s => χ (x s)) t)
        (trMu ((trFrameMat (p59FderivMatrix χ (x t))).mulVec (u t))))
    rw [hy_deriv_eq, hmu_eq, hpair]; ring

/-! ### Part 3: Conformal Christoffel identity & Clause (2) — Null-geodesic ODE uniqueness -/

private theorem c2_conformal_christoffelAction {g : MetricField} {σ : MPt → ℂ} {x v : MPt}
    (hg : ∀ a b, DifferentiableAt ℂ (fun y => g y a b) x)
    (hsym : ∀ a b, g x a b = g x b a)
    (hσ : DifferentiableAt ℂ σ x)
    (hσ0 : σ x ≠ 0) (hdet : (g x).det ≠ 0) (m : Index) :
    let g_conf : MetricField := fun y => (σ y ^ 2) • g y
    christoffelAction g_conf x v v m =
      christoffelAction g x v v m +
      2 * ((∑ a : Index, coordPartial a σ x * v a) / σ x) * v m -
      (∑ n : Index, (g x)⁻¹ m n * (coordPartial n σ x / σ x)) * metricPair (g x) v v := by
  intro g_conf
  have hinv_smul : (g_conf x)⁻¹ = (σ x ^ 2)⁻¹ • (g x)⁻¹ :=
    Matrix.inv_eq_left_inv (by
      dsimp only [g_conf]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 hσ0), one_smul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)])
  have hfirst : ∀ a b c : Index,
      metricFirst g_conf x a b c =
        2 * σ x * coordPartial a σ x * g x b c + σ x ^ 2 * metricFirst g x a b c := by
    intro a b c
    change coordPartial a (fun y => σ y ^ 2 * g y b c) x = _
    rw [coordPartial_mul (fun y => σ y ^ 2) (fun y => g y b c) x (hσ.pow 2) (hg b c) a]
    have hdsq : coordPartial a (fun y => σ y ^ 2) x = 2 * σ x * coordPartial a σ x := by
      have h1 : (fun y => σ y ^ 2) = fun y => σ y * σ y := funext fun y => sq (σ y)
      rw [h1, coordPartial_mul σ σ x hσ hσ a]; ring
    rw [hdsq]; rfl
  have hId : ∀ k : Index, (∑ n : Index, (g x)⁻¹ m n * g x k n) = (1 : Matrix Index Index ℂ) m k := by
    intro k
    have hm := congrArg (fun M : Matrix Index Index ℂ => M m k)
      (Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.2 hdet))
    simpa only [Matrix.mul_apply, hsym k] using hm
  have hconn : ∀ a b : Index,
      connection g_conf (ordinaryMetricInverse g_conf) x a b m =
        connection g (ordinaryMetricInverse g) x a b m +
        (coordPartial a σ x / σ x) * (1 : Matrix Index Index ℂ) m b +
        (coordPartial b σ x / σ x) * (1 : Matrix Index Index ℂ) m a -
        (∑ n : Index, (g x)⁻¹ m n * (coordPartial n σ x / σ x)) * g x a b := by
    intro a b
    simp only [connection, ordinaryMetricInverse, hinv_smul, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, smul_eq_mul, lowerConnection, hfirst]
    have hterm : ∀ n : Index,
        (σ x ^ 2)⁻¹ * (g x)⁻¹ m n *
          ((2 * σ x * coordPartial a σ x * g x b n + σ x ^ 2 * metricFirst g x a b n +
            (2 * σ x * coordPartial b σ x * g x a n + σ x ^ 2 * metricFirst g x b a n) -
            (2 * σ x * coordPartial n σ x * g x a b + σ x ^ 2 * metricFirst g x n a b)) / 2) =
        (g x)⁻¹ m n * ((metricFirst g x a b n + metricFirst g x b a n - metricFirst g x n a b) / 2) +
        (coordPartial a σ x / σ x) * ((g x)⁻¹ m n * g x b n) +
        (coordPartial b σ x / σ x) * ((g x)⁻¹ m n * g x a n) -
        ((g x)⁻¹ m n * (coordPartial n σ x / σ x)) * g x a b := fun n => by
      field_simp [hσ0]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hId]
  unfold christoffelAction
  simp_rw [hconn]
  have h1 : ∀ a b : Index,
      (connection g (ordinaryMetricInverse g) x a b m +
          coordPartial a σ x / σ x * (1 : Matrix Index Index ℂ) m b +
          coordPartial b σ x / σ x * (1 : Matrix Index Index ℂ) m a -
          (∑ n : Index, (g x)⁻¹ m n * (coordPartial n σ x / σ x)) * g x a b) * v a * v b =
      connection g (ordinaryMetricInverse g) x a b m * v a * v b +
        (coordPartial a σ x / σ x * v a) * ((1 : Matrix Index Index ℂ) m b * v b) +
        ((1 : Matrix Index Index ℂ) m a * v a) * (coordPartial b σ x / σ x * v b) -
        (∑ n : Index, (g x)⁻¹ m n * (coordPartial n σ x / σ x)) * (v a * (g x a b * v b)) :=
    fun a b => by ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hone : (∑ b : Index, (1 : Matrix Index Index ℂ) m b * v b) = v m := by
    simp [Matrix.one_apply]
  have hmp : (∑ a : Index, v a * ∑ b : Index, g x a b * v b) = metricPair (g x) v v := rfl
  have hdiv : (∑ a : Index, coordPartial a σ x / σ x * v a) = (∑ a : Index, coordPartial a σ x * v a) / σ x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hone, hmp, hdiv]
  ring

private theorem c2_jetTrunc_congr_inv_nhds
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {g₁ g₂ : ℂ → MetricField} {x₀ : MPt}
    (hg₁ : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x₀))
    (hg₂ : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x₀))
    (hdet₁ : (g₁ 0 x₀).det ≠ 0) (hdet₂ : (g₂ 0 x₀).det ≠ 0)
    (hcongr : ∀ᶠ y in 𝓝 x₀, ∀ a b : Index,
      jetTrunc N (fun ε => g₁ ε y a b) = jetTrunc N (fun ε => g₂ ε y a b)) :
    ∀ᶠ y in 𝓝 x₀, ∀ p q : Index,
      jetTrunc N (fun ε => (g₁ ε y)⁻¹ p q) = jetTrunc N (fun ε => (g₂ ε y)⁻¹ p q) := by
  have hg₁_nhds : ∀ᶠ y in 𝓝 x₀, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, y) := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    exact (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) x₀).eventually
      (hg₁ a b).eventually_analyticAt
  have hg₂_nhds : ∀ᶠ y in 𝓝 x₀, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, y) := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    exact (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) x₀).eventually
      (hg₂ a b).eventually_analyticAt
  have hdet1_nhds : ∀ᶠ y in 𝓝 x₀, (g₁ 0 y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun y => g₁ 0 y)
      (fun a b => c2_slice_snd (hg₁ a b))).continuousAt.eventually_ne hdet₁
  have hdet2_nhds : ∀ᶠ y in 𝓝 x₀, (g₂ 0 y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun y => g₂ 0 y)
      (fun a b => c2_slice_snd (hg₂ a b))).continuousAt.eventually_ne hdet₂
  show ∀ᶠ y in 𝓝 x₀, ∀ p q : Index,
      jetTrunc N (fun ε => (g₁ ε y)⁻¹ p q) = jetTrunc N (fun ε => (g₂ ε y)⁻¹ p q)
  have hinv_nhds : ∀ᶠ y in 𝓝 x₀, ∀ p q : Index,
      jetTrunc N (fun ε => (g₁ ε y)⁻¹ p q) = jetTrunc N (fun ε => (g₂ ε y)⁻¹ p q) := by
    filter_upwards [hg₁_nhds, hg₂_nhds, hcongr, hdet1_nhds, hdet2_nhds] with y hg1y hg2y hcy hd1 hd2 p q
    have hg1e : ∀ a b, AnalyticAt ℂ (fun ε => g₁ ε y a b) 0 := fun a b => c2_slice_eps (hg1y a b)
    have hg2e : ∀ a b, AnalyticAt ℂ (fun ε => g₂ ε y a b) 0 := fun a b => c2_slice_eps (hg2y a b)
    have hi1e : ∀ a b, AnalyticAt ℂ (fun ε => (g₁ ε y)⁻¹ a b) 0 := fun a b =>
      AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => g₁ ε y) hg1e hd1 a b
    have hi2e : ∀ a b, AnalyticAt ℂ (fun ε => (g₂ ε y)⁻¹ a b) 0 := fun a b =>
      AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => g₂ ε y) hg2e hd2 a b
    have hmul_id : ∀ a b : Index,
        jetTrunc N (fun ε => ((g₁ ε y)⁻¹ * g₂ ε y) a b) =
          jetTrunc N (fun _ => (1 : Matrix Index Index ℂ) a b) := by
      intro a b
      have h1 : jetTrunc N (fun ε => ∑ k : Index, (g₁ ε y)⁻¹ a k * g₂ ε y k b) =
          jetTrunc N (fun ε => ∑ k : Index, (g₁ ε y)⁻¹ a k * g₁ ε y k b) := by
        rw [c2_jt_sum jetCalc N Finset.univ _ (fun k _ => (hi1e a k).fun_mul (hg2e k b)),
          c2_jt_sum jetCalc N Finset.univ _ (fun k _ => (hi1e a k).fun_mul (hg1e k b))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [c2_jt_mul jetCalc N (hi1e a k) (hg2e k b),
          c2_jt_mul jetCalc N (hi1e a k) (hg1e k b), hcy k b]
      have h2 : (fun ε => ∑ k : Index, (g₁ ε y)⁻¹ a k * g₁ ε y k b) =ᶠ[𝓝 (0 : ℂ)]
          fun _ => (1 : Matrix Index Index ℂ) a b :=
        ((AnalyticMatrixInverse.analyticAt_det (fun ε => g₁ ε y) hg1e).continuousAt.eventually_ne hd1).mono
          fun ε hε => congrArg (fun M : Matrix Index Index ℂ => M a b)
            (Matrix.nonsing_inv_mul (g₁ ε y) (isUnit_iff_ne_zero.2 hε))
      exact h1.trans (c2_jt_congr jetCalc N h2)
    have hev_r : (fun ε => (g₁ ε y)⁻¹ p q) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, ((g₁ ε y)⁻¹ * g₂ ε y) p a * (g₂ ε y)⁻¹ a q :=
      ((AnalyticMatrixInverse.analyticAt_det (fun ε => g₂ ε y) hg2e).continuousAt.eventually_ne hd2).mono
        fun ε hε => by
          have h := congrArg (fun M : Matrix Index Index ℂ => M p q)
            (by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (g₂ ε y) (isUnit_iff_ne_zero.2 hε), Matrix.mul_one] :
              (g₁ ε y)⁻¹ * g₂ ε y * (g₂ ε y)⁻¹ = (g₁ ε y)⁻¹)
          exact h.symm
    have hprod_an : ∀ a : Index, AnalyticAt ℂ (fun ε => ((g₁ ε y)⁻¹ * g₂ ε y) p a) 0 := fun a =>
      Finset.analyticAt_fun_sum Finset.univ fun k _ => (hi1e p k).fun_mul (hg2e k a)
    rw [c2_jt_congr jetCalc N hev_r,
      c2_jt_sum jetCalc N Finset.univ _ (fun a _ => (hprod_an a).fun_mul (hi2e a q))]
    have hsum_eq : ∑ a : Index, jetTrunc N (fun ε => ((g₁ ε y)⁻¹ * g₂ ε y) p a * (g₂ ε y)⁻¹ a q) =
        ∑ a : Index, jetTrunc N (fun _ => (1 : Matrix Index Index ℂ) p a) * jetTrunc N (fun ε => (g₂ ε y)⁻¹ a q) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c2_jt_mul jetCalc N (hprod_an a) (hi2e a q), hmul_id p a]
    rw [hsum_eq, Finset.sum_eq_single p]
    · rw [Matrix.one_apply_eq, c2_jt_one jetCalc N, one_mul]
    · intro a _ hap; rw [Matrix.one_apply_ne hap.symm, c2_jt_zero jetCalc N, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ p) hm
  exact hinv_nhds

private theorem c2_jetTrunc_congr_conn_nhds
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {g₁ g₂ : ℂ → MetricField} {x₀ : MPt}
    (hg₁ : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x₀))
    (hg₂ : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x₀))
    (hdet₁ : (g₁ 0 x₀).det ≠ 0) (hdet₂ : (g₂ 0 x₀).det ≠ 0)
    (hcongr : ∀ᶠ y in 𝓝 x₀, ∀ a b : Index,
      jetTrunc N (fun ε => g₁ ε y a b) = jetTrunc N (fun ε => g₂ ε y a b))
    (m a b : Index) :
    ∀ᶠ y in 𝓝 x₀,
      jetTrunc N (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) y a b m) =
        jetTrunc N (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) y a b m) := by
  have hg₁_nhds : ∀ᶠ y in 𝓝 x₀, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, y) := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    exact (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) x₀).eventually
      (hg₁ a b).eventually_analyticAt
  have hg₂_nhds : ∀ᶠ y in 𝓝 x₀, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, y) := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    exact (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => ((0 : ℂ), y)) x₀).eventually
      (hg₂ a b).eventually_analyticAt
  have hdet1_nhds : ∀ᶠ y in 𝓝 x₀, (g₁ 0 y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun y => g₁ 0 y)
      (fun a b => c2_slice_snd (hg₁ a b))).continuousAt.eventually_ne hdet₁
  have hdet2_nhds : ∀ᶠ y in 𝓝 x₀, (g₂ 0 y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun y => g₂ 0 y)
      (fun a b => c2_slice_snd (hg₂ a b))).continuousAt.eventually_ne hdet₂
  have hinv_nhds := c2_jetTrunc_congr_inv_nhds jetCalc hg₁ hg₂ hdet₁ hdet₂ hcongr
  have hpd_nhds : ∀ a b c : Index, ∀ᶠ y in 𝓝 x₀,
      jetTrunc N (fun ε => coordPartial a (fun u => g₁ ε u b c) y) =
        jetTrunc N (fun ε => coordPartial a (fun u => g₂ ε u b c) y) := by
    intro a b c
    let H : ℂ × MPt → ℂ := fun p => g₁ p.1 p.2 b c - g₂ p.1 p.2 b c
    have hHA : AnalyticAt ℂ H (0, x₀) := (hg₁ b c).fun_sub (hg₂ b c)
    have hH0 : ∀ᶠ y in 𝓝 x₀, jetTrunc N (fun ε => H (ε, y)) = 0 := by
      filter_upwards [hg₁_nhds, hg₂_nhds, hcongr] with y hg1y hg2y hcy
      rw [c2_jt_sub jetCalc N (c2_slice_eps (hg1y b c)) (c2_slice_eps (hg2y b c)),
        hcy b c, sub_self]
    have hfd0 := c2_jt_fderiv_zero jetCalc N H x₀ hHA hH0 (Pi.single a 1)
    filter_upwards [hg₁_nhds, hg₂_nhds, hfd0] with y hg1y hg2y hfy
    have h1 : (fun ε => fderiv ℂ H (ε, y) (0, Pi.single a 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => coordPartial a (fun u => g₁ ε u b c) y - coordPartial a (fun u => g₂ ε u b c) y := by
      filter_upwards [((continuousAt_id.prodMk continuousAt_const).eventually (hg1y b c).eventually_analyticAt),
        ((continuousAt_id.prodMk continuousAt_const).eventually (hg2y b c).eventually_analyticAt)] with ε h1ε h2ε
      have hd1 : DifferentiableAt ℂ (fun u => g₁ ε u b c) y := (c2_slice_snd h1ε).differentiableAt
      have hd2 : DifferentiableAt ℂ (fun u => g₂ ε u b c) y := (c2_slice_snd h2ε).differentiableAt
      have hcomp : HasFDerivAt (fun u => H (ε, u))
          ((fderiv ℂ H (ε, y)).comp ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ MPt))) y :=
        (h1ε.fun_sub h2ε).differentiableAt.hasFDerivAt.comp y
          ((hasFDerivAt_const (𝕜 := ℂ) ε y).prodMk (hasFDerivAt_id y))
      have hsub : fderiv ℂ (fun u => H (ε, u)) y (Pi.single a 1) =
          coordPartial a (fun u => g₁ ε u b c) y - coordPartial a (fun u => g₂ ε u b c) y := by
        rw [coordPartial_eq_fderiv _ y hd1 a, coordPartial_eq_fderiv _ y hd2 a,
          show (fun u => H (ε, u)) = (fun u => g₁ ε u b c) - (fun u => g₂ ε u b c) from rfl,
          (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]; rfl
      rw [← hsub, hcomp.fderiv]; rfl
    rw [c2_jt_congr jetCalc N h1,
      c2_jt_sub jetCalc N (c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y b c) a))
        (c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y b c) a))] at hfy
    exact sub_eq_zero.mp hfy
  have hpd_all : ∀ᶠ y in 𝓝 x₀, ∀ p q r : Index,
      jetTrunc N (fun ε => coordPartial p (fun u => g₁ ε u q r) y) =
        jetTrunc N (fun ε => coordPartial p (fun u => g₂ ε u q r) y) := by
    rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
    rw [Filter.eventually_all]; intro r; exact hpd_nhds p q r
  filter_upwards [hg₁_nhds, hg₂_nhds, hdet1_nhds, hdet2_nhds, hinv_nhds, hpd_all] with y hg1y hg2y hd1 hd2 hinv hpd
  have hi1 : ∀ p q, AnalyticAt ℂ (fun ε => (g₁ ε y)⁻¹ p q) 0 := fun p q =>
    AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => g₁ ε y) (fun r s => c2_slice_eps (hg1y r s)) hd1 p q
  have hi2 : ∀ p q, AnalyticAt ℂ (fun ε => (g₂ ε y)⁻¹ p q) 0 := fun p q =>
    AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => g₂ ε y) (fun r s => c2_slice_eps (hg2y r s)) hd2 p q
  have hl1 : ∀ n : Index, AnalyticAt ℂ (fun ε => lowerConnection (metricFirst (g₁ ε) y) a b n) 0 := fun n =>
    (((c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y b n) a)).fun_add
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y a n) b))).fun_sub
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y a b) n))).div_const
  have hl2 : ∀ n : Index, AnalyticAt ℂ (fun ε => lowerConnection (metricFirst (g₂ ε) y) a b n) 0 := fun n =>
    (((c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y b n) a)).fun_add
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y a n) b))).fun_sub
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y a b) n))).div_const
  simp only [connection, ordinaryMetricInverse, Matrix.mulVec, dotProduct]
  rw [c2_jt_sum jetCalc N Finset.univ _ (fun n _ => (hi1 m n).fun_mul (hl1 n)),
    c2_jt_sum jetCalc N Finset.univ _ (fun n _ => (hi2 m n).fun_mul (hl2 n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [c2_jt_mul jetCalc N (hi1 m n) (hl1 n), c2_jt_mul jetCalc N (hi2 m n) (hl2 n), hinv m n]
  congr 1
  simp only [lowerConnection, metricFirst, div_eq_mul_inv]
  rw [c2_jt_mul jetCalc N (((c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y b n) a)).fun_add
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y a n) b))).fun_sub
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y a b) n))) analyticAt_const,
    c2_jt_mul jetCalc N (((c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y b n) a)).fun_add
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y a n) b))).fun_sub
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y a b) n))) analyticAt_const,
    c2_jt_sub jetCalc N ((c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y b n) a)).fun_add
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y a n) b)))
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y a b) n)),
    c2_jt_sub jetCalc N ((c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y b n) a)).fun_add
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y a n) b)))
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y a b) n)),
    c2_jt_add jetCalc N (c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y b n) a))
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg1y a n) b)),
    c2_jt_add jetCalc N (c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y b n) a))
      (c2_slice_eps (c2_param_coordPartial_analyticAt (hg2y a n) b)),
    hpd a b n, hpd b a n, hpd n a b]

private theorem c2_jetTrunc_congr_christoffel_nhds
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {g₁ g₂ : ℂ → MetricField} {x v : ℂ → MPt}
    (hg₁ : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x 0))
    (hg₂ : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x 0))
    (hdet₁ : (g₁ 0 (x 0)).det ≠ 0) (hdet₂ : (g₂ 0 (x 0)).det ≠ 0)
    (hcongr : ∀ᶠ y in 𝓝 (x 0), ∀ a b : Index,
      jetTrunc N (fun ε => g₁ ε y a b) = jetTrunc N (fun ε => g₂ ε y a b))
    (hxA : ∀ a : Index, AnalyticAt ℂ (fun ε => x ε a) 0)
    (hvA : ∀ a : Index, AnalyticAt ℂ (fun ε => v ε a) 0)
    (m : Index) :
    jetTrunc N (fun ε => christoffelAction (g₁ ε) (x ε) (v ε) (v ε) m) =
      jetTrunc N (fun ε => christoffelAction (g₂ ε) (x ε) (v ε) (v ε) m) := by
  have hconn_nhds := fun a b => c2_jetTrunc_congr_conn_nhds jetCalc hg₁ hg₂ hdet₁ hdet₂ hcongr m a b
  have hxpA : AnalyticAt ℂ x 0 := AnalyticAt.pi hxA
  have hc1A : ∀ a b, AnalyticAt ℂ (fun ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) (x ε) a b m) 0 :=
    fun a b => c2_comp_id_prod (c2_param_connection_analyticAt hg₁ hdet₁ a b m) hxpA
  have hc2A : ∀ a b, AnalyticAt ℂ (fun ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) (x ε) a b m) 0 :=
    fun a b => c2_comp_id_prod (c2_param_connection_analyticAt hg₂ hdet₂ a b m) hxpA
  refine c2_jt_christoffel_congr jetCalc N
    (fun a b ε => connection (g₁ ε) (ordinaryMetricInverse (g₁ ε)) (x ε) a b m)
    (fun a b ε => connection (g₂ ε) (ordinaryMetricInverse (g₂ ε)) (x ε) a b m)
    v v hc1A hc2A hvA hvA fun a b => ?_
  rw [c2_jt_mul jetCalc N ((hc1A a b).fun_mul (hvA a)) (hvA b),
    c2_jt_mul jetCalc N ((hc2A a b).fun_mul (hvA a)) (hvA b),
    c2_jt_mul jetCalc N (hc1A a b) (hvA a),
    c2_jt_mul jetCalc N (hc2A a b) (hvA a),
    compCong Index N
      (fun p => connection (g₁ p.1) (ordinaryMetricInverse (g₁ p.1)) p.2 a b m)
      (fun p => connection (g₂ p.1) (ordinaryMetricInverse (g₂ p.1)) p.2 a b m)
      x x hxpA hxpA
      (c2_param_connection_analyticAt hg₁ hdet₁ a b m)
      (c2_param_connection_analyticAt hg₂ hdet₂ a b m)
      (hconn_nhds a b) rfl]

private theorem c2_flat_connection_zero {g : MetricField} {y : MPt}
    (hflat : ∀ᶠ u in 𝓝 y, g u = FixedTangent.metric) (a b m : Index) :
    connection g (ordinaryMetricInverse g) y a b m = 0 := by
  have hfirst : ∀ p q r : Index, metricFirst g y p q r = 0 := fun p q r => by
    have hev : (fun u => g u q r) =ᶠ[𝓝 y] fun _ => FixedTangent.metric q r :=
      hflat.mono fun u hu => by dsimp only; rw [hu]
    rw [show metricFirst g y p q r = coordPartial p (fun u => g u q r) y from rfl,
      coordPartial_congr hev p, coordPartial_eq_fderiv _ y (differentiableAt_const _) p,
      (hasFDerivAt_const (𝕜 := ℂ) _ y).fderiv]; rfl
  simp only [connection, lowerConnection, hfirst, add_zero, sub_self, zero_div]
  exact congrFun (Matrix.mulVec_zero _) m

private theorem c2_ode_step_zero
    (cocycle : T_5_4_strict_bundle_transport_cocycle_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {U : Set ℂ} {t₀ : ℂ} {η ρ₀ : ℝ}
    {g_off : ℂ → MetricField} {y₁ y₂ v₁ v₂ : ℂ → ℂ → MPt} {s' : ℂ → ℂ → ℂ}
    (hUo : IsOpen U) (hUp : IsPreconnected U) (ht₀ : t₀ ∈ U) (hη : 0 < η)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀))
    (hg0 : ∀ y ∈ ball (0 : Point) ρ₀, g_off 0 y = FixedTangent.metric)
    (hAn : ∀ t ∈ U, (∀ a : Index,
        AnalyticAt ℂ (fun p : ℂ × ℂ => y₁ p.1 p.2 a) (0, t) ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => y₂ p.1 p.2 a) (0, t) ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => v₁ p.1 p.2 a) (0, t) ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => v₂ p.1 p.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => s' p.1 p.2) (0, t) ∧
      y₁ 0 t ∈ ball (0 : Point) ρ₀ ∧ y₂ 0 t ∈ ball (0 : Point) ρ₀)
    (hdy : ∀ t ∈ U, ∀ a : Index,
      jetTrunc N (fun ε => deriv (fun τ => y₁ ε τ a) t) = jetTrunc N (fun ε => s' ε t * v₁ ε t a) ∧
      jetTrunc N (fun ε => deriv (fun τ => y₂ ε τ a) t) = jetTrunc N (fun ε => s' ε t * v₂ ε t a))
    (hdv : ∀ t ∈ U, ∀ m : Index,
      jetTrunc N (fun ε => deriv (fun τ => v₁ ε τ m) t +
        s' ε t * christoffelAction (g_off ε) (y₁ ε t) (v₁ ε t) (v₁ ε t) m) = 0 ∧
      jetTrunc N (fun ε => deriv (fun τ => v₂ ε τ m) t +
        s' ε t * christoffelAction (g_off ε) (y₂ ε t) (v₂ ε t) (v₂ ε t) m) = 0)
    (hinit : ∀ a : Index,
      jetTrunc N (fun ε => y₁ ε t₀ a) = jetTrunc N (fun ε => y₂ ε t₀ a) ∧
      jetTrunc N (fun ε => v₁ ε t₀ a) = jetTrunc N (fun ε => v₂ ε t₀ a)) :
    ∀ t ∈ U, ∀ a : Index,
      jetTrunc 0 (fun ε => y₁ ε t a) = jetTrunc 0 (fun ε => y₂ ε t a) ∧
      jetTrunc 0 (fun ε => v₁ ε t a) = jetTrunc 0 (fun ε => v₂ ε t a) := by
  have htrunc_le : ∀ {f g : ℂ → ℂ}, jetTrunc N f = jetTrunc N g → jetTrunc 0 f = jetTrunc 0 g := fun h =>
    (c2_jt_eq_iff jetCalc 0 _ _).2 fun j hj =>
      (c2_jt_eq_iff jetCalc N _ _).1 h j (hj.trans (Nat.zero_le N))
  have htrunc_zero : ∀ {f : ℂ → ℂ}, jetTrunc N f = 0 → jetTrunc 0 f = 0 := fun h =>
    (c2_jt_eq_zero_iff jetCalc 0 _).2 fun j hj =>
      (c2_jt_eq_zero_iff jetCalc N _).1 h j (hj.trans (Nat.zero_le N))
  have hv_eq : ∀ s ∈ U, ∀ m : Index, jetTrunc 0 (fun ε => v₁ ε s m) = jetTrunc 0 (fun ε => v₂ ε s m) := by
    intro s hs m
    have hdiff : jetTrunc 0 (fun ε => v₁ ε s m - v₂ ε s m) = 0 := by
      refine cocycle.1 0 hUo hUp ht₀
        (fun τ hτ => ((hAn τ hτ).1 m).2.2.1.fun_sub ((hAn τ hτ).1 m).2.2.2) ?_ ?_ s hs
      · rw [c2_jt_sub jetCalc 0 (c2_slice_eps ((hAn t₀ ht₀).1 m).2.2.1)
          (c2_slice_eps ((hAn t₀ ht₀).1 m).2.2.2), htrunc_le (hinit m).2, sub_self]
      · intro τ hτ
        have hΓ0 : ∀ (y : MPt) (v : MPt), y ∈ ball (0 : Point) ρ₀ →
            christoffelAction (g_off 0) y v v m = 0 := fun y v hy => by
          simp only [christoffelAction]
          refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
          rw [c2_flat_connection_zero (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hg0), zero_mul, zero_mul]
        have hd1 := htrunc_zero (hdv τ hτ m).1
        have hd2 := htrunc_zero (hdv τ hτ m).2
        have hdv1A : AnalyticAt ℂ (fun ε => deriv (fun u => v₁ ε u m) τ) 0 :=
          c2_slice_eps (c2_jt_param_deriv jetCalc ((hAn τ hτ).1 m).2.2.1)
        have hdv2A : AnalyticAt ℂ (fun ε => deriv (fun u => v₂ ε u m) τ) 0 :=
          c2_slice_eps (c2_jt_param_deriv jetCalc ((hAn τ hτ).1 m).2.2.2)
        have hch1A : AnalyticAt ℂ (fun ε => s' ε τ * christoffelAction (g_off ε) (y₁ ε τ) (v₁ ε τ) (v₁ ε τ) m) 0 :=
          (c2_slice_eps (hAn τ hτ).2.1).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
            Finset.analyticAt_fun_sum Finset.univ fun q _ =>
              ((c2_comp (c2_param_connection_analyticAt (fun r c => hgA r c (0, y₁ 0 τ) ⟨mem_ball_self hη, (hAn τ hτ).2.2.1⟩)
                (by rw [hg0 _ (hAn τ hτ).2.2.1]; exact c2_flat_det_ne_zero) p q m)
                (analyticAt_id.prod (AnalyticAt.pi fun c => c2_slice_eps ((hAn τ hτ).1 c).1))).fun_mul
                (c2_slice_eps ((hAn τ hτ).1 p).2.2.1)).fun_mul (c2_slice_eps ((hAn τ hτ).1 q).2.2.1))
        have hch2A : AnalyticAt ℂ (fun ε => s' ε τ * christoffelAction (g_off ε) (y₂ ε τ) (v₂ ε τ) (v₂ ε τ) m) 0 :=
          (c2_slice_eps (hAn τ hτ).2.1).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
            Finset.analyticAt_fun_sum Finset.univ fun q _ =>
              ((c2_comp (c2_param_connection_analyticAt (fun r c => hgA r c (0, y₂ 0 τ) ⟨mem_ball_self hη, (hAn τ hτ).2.2.2⟩)
                (by rw [hg0 _ (hAn τ hτ).2.2.2]; exact c2_flat_det_ne_zero) p q m)
                (analyticAt_id.prod (AnalyticAt.pi fun c => c2_slice_eps ((hAn τ hτ).1 c).2.1))).fun_mul
                (c2_slice_eps ((hAn τ hτ).1 p).2.2.2)).fun_mul (c2_slice_eps ((hAn τ hτ).1 q).2.2.2))
        have hch10 : jetTrunc 0 (fun ε => s' ε τ * christoffelAction (g_off ε) (y₁ ε τ) (v₁ ε τ) (v₁ ε τ) m) = 0 := by
          rw [c2_jt_eq_zero_iff jetCalc]
          intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
          simp [ampTaylorCoeff, iteratedDeriv_zero, hΓ0 _ _ (hAn τ hτ).2.2.1]
        have hch20 : jetTrunc 0 (fun ε => s' ε τ * christoffelAction (g_off ε) (y₂ ε τ) (v₂ ε τ) (v₂ ε τ) m) = 0 := by
          rw [c2_jt_eq_zero_iff jetCalc]
          intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
          simp [ampTaylorCoeff, iteratedDeriv_zero, hΓ0 _ _ (hAn τ hτ).2.2.2]
        rw [c2_jt_add jetCalc 0 hdv1A hch1A, hch10, add_zero] at hd1
        rw [c2_jt_add jetCalc 0 hdv2A hch2A, hch20, add_zero] at hd2
        have hsub_ev : (fun ε => deriv (fun u => v₁ ε u m - v₂ ε u m) τ) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => deriv (fun u => v₁ ε u m) τ - deriv (fun u => v₂ ε u m) τ := by
          filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually ((hAn τ hτ).1 m).2.2.1.eventually_analyticAt,
            (continuousAt_id.prodMk continuousAt_const).eventually ((hAn τ hτ).1 m).2.2.2.eventually_analyticAt] with ε h1ε h2ε
          exact deriv_sub (c2_slice_snd h1ε).differentiableAt (c2_slice_snd h2ε).differentiableAt
        rw [c2_jt_congr jetCalc 0 hsub_ev, c2_jt_sub jetCalc 0 hdv1A hdv2A, hd1, hd2, sub_self]
    rw [c2_jt_sub jetCalc 0 (c2_slice_eps ((hAn s hs).1 m).2.2.1)
      (c2_slice_eps ((hAn s hs).1 m).2.2.2)] at hdiff
    exact sub_eq_zero.mp hdiff
  intro t ht a
  have hy_eq : jetTrunc 0 (fun ε => y₁ ε t a - y₂ ε t a) = 0 := by
    refine cocycle.1 0 hUo hUp ht₀
      (fun τ hτ => ((hAn τ hτ).1 a).1.fun_sub ((hAn τ hτ).1 a).2.1) ?_ ?_ t ht
    · rw [c2_jt_sub jetCalc 0 (c2_slice_eps ((hAn t₀ ht₀).1 a).1)
        (c2_slice_eps ((hAn t₀ ht₀).1 a).2.1), htrunc_le (hinit a).1, sub_self]
    · intro τ hτ
      have hdy1A := c2_slice_eps (c2_jt_param_deriv jetCalc ((hAn τ hτ).1 a).1)
      have hdy2A := c2_slice_eps (c2_jt_param_deriv jetCalc ((hAn τ hτ).1 a).2.1)
      have hsub_ev : (fun ε => deriv (fun u => y₁ ε u a - y₂ ε u a) τ) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => deriv (fun u => y₁ ε u a) τ - deriv (fun u => y₂ ε u a) τ := by
        filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually ((hAn τ hτ).1 a).1.eventually_analyticAt,
          (continuousAt_id.prodMk continuousAt_const).eventually ((hAn τ hτ).1 a).2.1.eventually_analyticAt] with ε h1ε h2ε
        exact deriv_sub (c2_slice_snd h1ε).differentiableAt (c2_slice_snd h2ε).differentiableAt
      rw [c2_jt_congr jetCalc 0 hsub_ev, c2_jt_sub jetCalc 0 hdy1A hdy2A,
        htrunc_le (hdy τ hτ a).1, htrunc_le (hdy τ hτ a).2,
        c2_jt_mul jetCalc 0 (c2_slice_eps (hAn τ hτ).2.1) (c2_slice_eps ((hAn τ hτ).1 a).2.2.1),
        c2_jt_mul jetCalc 0 (c2_slice_eps (hAn τ hτ).2.1) (c2_slice_eps ((hAn τ hτ).1 a).2.2.2),
        hv_eq τ hτ a, sub_self]
  rw [c2_jt_sub jetCalc 0 (c2_slice_eps ((hAn t ht).1 a).1)
    (c2_slice_eps ((hAn t ht).1 a).2.1)] at hy_eq
  exact ⟨sub_eq_zero.mp hy_eq, hv_eq t ht a⟩

private theorem c2_ode_step_succ_christoffel
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {k : ℕ} {η ρ₀ : ℝ}
    {g_off : ℂ → MetricField} {y₁ y₂ v₁ v₂ : ℂ → MPt}
    (hη : 0 < η)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀))
    (hg0 : ∀ y ∈ ball (0 : Point) ρ₀, g_off 0 y = FixedTangent.metric)
    (hy1A : ∀ c : Index, AnalyticAt ℂ (fun ε => y₁ ε c) 0)
    (hy2A : ∀ c : Index, AnalyticAt ℂ (fun ε => y₂ ε c) 0)
    (hv1A : ∀ c : Index, AnalyticAt ℂ (fun ε => v₁ ε c) 0)
    (hv2A : ∀ c : Index, AnalyticAt ℂ (fun ε => v₂ ε c) 0)
    (hy1_ball : y₁ 0 ∈ ball (0 : Point) ρ₀)
    (hih : ∀ c : Index,
      jetTrunc k (fun ε => y₁ ε c) = jetTrunc k (fun ε => y₂ ε c) ∧
      jetTrunc k (fun ε => v₁ ε c) = jetTrunc k (fun ε => v₂ ε c))
    (m : Index) :
    AnalyticAt ℂ (fun ε => christoffelAction (g_off ε) (y₁ ε) (v₁ ε) (v₁ ε) m) 0 ∧
    AnalyticAt ℂ (fun ε => christoffelAction (g_off ε) (y₂ ε) (v₂ ε) (v₂ ε) m) 0 ∧
    jetTrunc (k + 1) (fun ε => christoffelAction (g_off ε) (y₁ ε) (v₁ ε) (v₁ ε) m) =
      jetTrunc (k + 1) (fun ε => christoffelAction (g_off ε) (y₂ ε) (v₂ ε) (v₂ ε) m) := by
  have hy0_eq : y₁ 0 = y₂ 0 := funext fun c => by
    have hc := (c2_jt_eq_iff jetCalc k _ _).1 (hih c).1 0 (Nat.zero_le k)
    simpa [ampTaylorCoeff, iteratedDeriv_zero] using hc
  have hy1p : AnalyticAt ℂ y₁ 0 := AnalyticAt.pi hy1A
  have hy2p : AnalyticAt ℂ y₂ 0 := AnalyticAt.pi hy2A
  have hc_an : ∀ p q : Index, AnalyticAt ℂ (fun w : ℂ × Point =>
      connection (g_off w.1) (ordinaryMetricInverse (g_off w.1)) w.2 p q m) (0, y₁ 0) := fun p q =>
    c2_param_connection_analyticAt (fun r c => hgA r c (0, y₁ 0) ⟨mem_ball_self hη, hy1_ball⟩)
      (by rw [hg0 _ hy1_ball]; exact c2_flat_det_ne_zero) p q m
  have hc1_an : ∀ p q : Index, AnalyticAt ℂ (fun ε =>
      connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m) 0 := fun p q =>
    c2_comp_id_prod (hc_an p q) hy1p
  have hc2_an : ∀ p q : Index, AnalyticAt ℂ (fun ε =>
      connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₂ ε) p q m) 0 := fun p q =>
    c2_comp_id_prod (by rw [hy0_eq] at hc_an; exact hc_an p q) hy2p
  have hch1A : AnalyticAt ℂ (fun ε => christoffelAction (g_off ε) (y₁ ε) (v₁ ε) (v₁ ε) m) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ => Finset.analyticAt_fun_sum Finset.univ fun q _ =>
      ((hc1_an p q).fun_mul (hv1A p)).fun_mul (hv1A q)
  have hch2A : AnalyticAt ℂ (fun ε => christoffelAction (g_off ε) (y₂ ε) (v₂ ε) (v₂ ε) m) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ => Finset.analyticAt_fun_sum Finset.univ fun q _ =>
      ((hc2_an p q).fun_mul (hv2A p)).fun_mul (hv2A q)
  refine ⟨hch1A, hch2A, c2_jt_christoffel_congr jetCalc (k + 1)
    (fun p q ε => connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m)
    (fun p q ε => connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₂ ε) p q m)
    v₁ v₂ hc1_an hc2_an hv1A hv2A fun p q => ?_⟩
  have hconn_step : jetTrunc (k + 1) (fun ε =>
      connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m) =
      jetTrunc (k + 1) (fun ε =>
      connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₂ ε) p q m) :=
    c2_jt_step_up jetCalc k
      (fun w : ℂ × Point => connection (g_off w.1) (ordinaryMetricInverse (g_off w.1)) w.2 p q m)
      y₁ y₂ (hc_an p q) hy1A hy2A
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy1_ball) fun y hy => by
        rw [c2_flat_connection_zero (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hg0),
          c2_flat_connection_zero (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy1_ball) hg0)])
      (funext fun c => (hih c).1)
  have hΓ0_val : connection (g_off 0) (ordinaryMetricInverse (g_off 0)) (y₁ 0) p q m = 0 :=
    c2_flat_connection_zero (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy1_ball) hg0) p q m
  have hvprod_k : jetTrunc k (fun ε => v₁ ε p * v₁ ε q - v₂ ε p * v₂ ε q) = 0 := by
    rw [c2_jt_sub jetCalc k ((hv1A p).fun_mul (hv1A q)) ((hv2A p).fun_mul (hv2A q)),
      c2_jt_mul jetCalc k (hv1A p) (hv1A q), c2_jt_mul jetCalc k (hv2A p) (hv2A q),
      (hih p).2, (hih q).2, sub_self]
  have hmul_zero := c2_jt_mul_step_zero jetCalc k (hc1_an p q)
    (((hv1A p).fun_mul (hv1A q)).fun_sub ((hv2A p).fun_mul (hv2A q))) hΓ0_val hvprod_k
  have hprod1 : jetTrunc (k + 1) (fun ε =>
      connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m * (v₁ ε p * v₁ ε q)) =
      jetTrunc (k + 1) (fun ε =>
      connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m * (v₂ ε p * v₂ ε q)) := by
    have hsub_eq : (fun ε => connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m *
        (v₁ ε p * v₁ ε q - v₂ ε p * v₂ ε q)) =
      fun ε => connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m * (v₁ ε p * v₁ ε q) -
        connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m * (v₂ ε p * v₂ ε q) :=
      funext fun _ => by ring
    rw [hsub_eq, c2_jt_sub jetCalc (k + 1)
      ((hc1_an p q).fun_mul ((hv1A p).fun_mul (hv1A q)))
      ((hc1_an p q).fun_mul ((hv2A p).fun_mul (hv2A q)))] at hmul_zero
    exact sub_eq_zero.mp hmul_zero
  calc jetTrunc (k + 1) (fun ε => connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m * v₁ ε p * v₁ ε q)
      = jetTrunc (k + 1) (fun ε => connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m * (v₁ ε p * v₁ ε q)) := by
        simp only [mul_assoc]
    _ = jetTrunc (k + 1) (fun ε => connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₁ ε) p q m * (v₂ ε p * v₂ ε q)) := hprod1
    _ = jetTrunc (k + 1) (fun ε => connection (g_off ε) (ordinaryMetricInverse (g_off ε)) (y₂ ε) p q m * (v₂ ε p * v₂ ε q)) := by
        rw [c2_jt_mul jetCalc (k + 1) (hc1_an p q) ((hv2A p).fun_mul (hv2A q)),
          c2_jt_mul jetCalc (k + 1) (hc2_an p q) ((hv2A p).fun_mul (hv2A q)), hconn_step]
    _ = _ := by simp only [mul_assoc]

private theorem c2_ode_step_succ
    (cocycle : T_5_4_strict_bundle_transport_cocycle_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N k : ℕ} {U : Set ℂ} {t₀ : ℂ} {η ρ₀ : ℝ}
    {g_off : ℂ → MetricField} {y₁ y₂ v₁ v₂ : ℂ → ℂ → MPt} {s' : ℂ → ℂ → ℂ}
    (hk1 : k + 1 ≤ N)
    (hUo : IsOpen U) (hUp : IsPreconnected U) (ht₀ : t₀ ∈ U) (hη : 0 < η)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀))
    (hg0 : ∀ y ∈ ball (0 : Point) ρ₀, g_off 0 y = FixedTangent.metric)
    (hAn : ∀ t ∈ U, (∀ a : Index,
        AnalyticAt ℂ (fun p : ℂ × ℂ => y₁ p.1 p.2 a) (0, t) ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => y₂ p.1 p.2 a) (0, t) ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => v₁ p.1 p.2 a) (0, t) ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => v₂ p.1 p.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => s' p.1 p.2) (0, t) ∧
      y₁ 0 t ∈ ball (0 : Point) ρ₀ ∧ y₂ 0 t ∈ ball (0 : Point) ρ₀)
    (hdy : ∀ t ∈ U, ∀ a : Index,
      jetTrunc N (fun ε => deriv (fun τ => y₁ ε τ a) t) = jetTrunc N (fun ε => s' ε t * v₁ ε t a) ∧
      jetTrunc N (fun ε => deriv (fun τ => y₂ ε τ a) t) = jetTrunc N (fun ε => s' ε t * v₂ ε t a))
    (hdv : ∀ t ∈ U, ∀ m : Index,
      jetTrunc N (fun ε => deriv (fun τ => v₁ ε τ m) t +
        s' ε t * christoffelAction (g_off ε) (y₁ ε t) (v₁ ε t) (v₁ ε t) m) = 0 ∧
      jetTrunc N (fun ε => deriv (fun τ => v₂ ε τ m) t +
        s' ε t * christoffelAction (g_off ε) (y₂ ε t) (v₂ ε t) (v₂ ε t) m) = 0)
    (hinit : ∀ a : Index,
      jetTrunc N (fun ε => y₁ ε t₀ a) = jetTrunc N (fun ε => y₂ ε t₀ a) ∧
      jetTrunc N (fun ε => v₁ ε t₀ a) = jetTrunc N (fun ε => v₂ ε t₀ a))
    (hih : ∀ t ∈ U, ∀ a : Index,
      jetTrunc k (fun ε => y₁ ε t a) = jetTrunc k (fun ε => y₂ ε t a) ∧
      jetTrunc k (fun ε => v₁ ε t a) = jetTrunc k (fun ε => v₂ ε t a)) :
    ∀ t ∈ U, ∀ a : Index,
      jetTrunc (k + 1) (fun ε => y₁ ε t a) = jetTrunc (k + 1) (fun ε => y₂ ε t a) ∧
      jetTrunc (k + 1) (fun ε => v₁ ε t a) = jetTrunc (k + 1) (fun ε => v₂ ε t a) := by
  have htrunc_le : ∀ {f g : ℂ → ℂ}, jetTrunc N f = jetTrunc N g →
      jetTrunc (k + 1) f = jetTrunc (k + 1) g := fun h =>
    (c2_jt_eq_iff jetCalc (k + 1) _ _).2 fun j hj =>
      (c2_jt_eq_iff jetCalc N _ _).1 h j (hj.trans hk1)
  have htrunc_zero : ∀ {f : ℂ → ℂ}, jetTrunc N f = 0 → jetTrunc (k + 1) f = 0 := fun h =>
    (c2_jt_eq_zero_iff jetCalc (k + 1) _).2 fun j hj =>
      (c2_jt_eq_zero_iff jetCalc N _).1 h j (hj.trans hk1)
  have hv_eq : ∀ s ∈ U, ∀ m : Index,
      jetTrunc (k + 1) (fun ε => v₁ ε s m) = jetTrunc (k + 1) (fun ε => v₂ ε s m) := by
    intro s hs m
    have hdiff : jetTrunc (k + 1) (fun ε => v₁ ε s m - v₂ ε s m) = 0 := by
      refine cocycle.1 (k + 1) hUo hUp ht₀
        (fun τ hτ => ((hAn τ hτ).1 m).2.2.1.fun_sub ((hAn τ hτ).1 m).2.2.2) ?_ ?_ s hs
      · rw [c2_jt_sub jetCalc (k + 1) (c2_slice_eps ((hAn t₀ ht₀).1 m).2.2.1)
          (c2_slice_eps ((hAn t₀ ht₀).1 m).2.2.2), htrunc_le (hinit m).2, sub_self]
      · intro τ hτ
        have hdv1A := c2_slice_eps (c2_jt_param_deriv jetCalc ((hAn τ hτ).1 m).2.2.1)
        have hdv2A := c2_slice_eps (c2_jt_param_deriv jetCalc ((hAn τ hτ).1 m).2.2.2)
        have ⟨hch1A, hch2A, hΓ_eq⟩ := c2_ode_step_succ_christoffel jetCalc hη hgA hg0
          (fun c => c2_slice_eps ((hAn τ hτ).1 c).1) (fun c => c2_slice_eps ((hAn τ hτ).1 c).2.1)
          (fun c => c2_slice_eps ((hAn τ hτ).1 c).2.2.1) (fun c => c2_slice_eps ((hAn τ hτ).1 c).2.2.2)
          (hAn τ hτ).2.2.1 (hih τ hτ) m
        have hd1 := htrunc_zero (hdv τ hτ m).1
        have hd2 := htrunc_zero (hdv τ hτ m).2
        rw [c2_jt_add jetCalc (k + 1) hdv1A ((c2_slice_eps (hAn τ hτ).2.1).fun_mul hch1A),
          c2_jt_mul jetCalc (k + 1) (c2_slice_eps (hAn τ hτ).2.1) hch1A] at hd1
        rw [c2_jt_add jetCalc (k + 1) hdv2A ((c2_slice_eps (hAn τ hτ).2.1).fun_mul hch2A),
          c2_jt_mul jetCalc (k + 1) (c2_slice_eps (hAn τ hτ).2.1) hch2A] at hd2
        have hdv_eq : jetTrunc (k + 1) (fun ε => deriv (fun u => v₁ ε u m) τ) =
            jetTrunc (k + 1) (fun ε => deriv (fun u => v₂ ε u m) τ) := by
          rw [← hΓ_eq] at hd2
          exact (eq_neg_of_add_eq_zero_left hd1).trans (eq_neg_of_add_eq_zero_left hd2).symm
        have hsub_ev : (fun ε => deriv (fun u => v₁ ε u m - v₂ ε u m) τ) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => deriv (fun u => v₁ ε u m) τ - deriv (fun u => v₂ ε u m) τ := by
          filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually ((hAn τ hτ).1 m).2.2.1.eventually_analyticAt,
            (continuousAt_id.prodMk continuousAt_const).eventually ((hAn τ hτ).1 m).2.2.2.eventually_analyticAt] with ε h1ε h2ε
          exact deriv_sub (c2_slice_snd h1ε).differentiableAt (c2_slice_snd h2ε).differentiableAt
        rw [c2_jt_congr jetCalc (k + 1) hsub_ev, c2_jt_sub jetCalc (k + 1) hdv1A hdv2A, hdv_eq, sub_self]
    rw [c2_jt_sub jetCalc (k + 1) (c2_slice_eps ((hAn s hs).1 m).2.2.1)
      (c2_slice_eps ((hAn s hs).1 m).2.2.2)] at hdiff
    exact sub_eq_zero.mp hdiff
  intro t ht a
  have hy_diff : jetTrunc (k + 1) (fun ε => y₁ ε t a - y₂ ε t a) = 0 := by
    refine cocycle.1 (k + 1) hUo hUp ht₀
      (fun τ hτ => ((hAn τ hτ).1 a).1.fun_sub ((hAn τ hτ).1 a).2.1) ?_ ?_ t ht
    · rw [c2_jt_sub jetCalc (k + 1) (c2_slice_eps ((hAn t₀ ht₀).1 a).1)
        (c2_slice_eps ((hAn t₀ ht₀).1 a).2.1), htrunc_le (hinit a).1, sub_self]
    · intro τ hτ
      have hdy1A := c2_slice_eps (c2_jt_param_deriv jetCalc ((hAn τ hτ).1 a).1)
      have hdy2A := c2_slice_eps (c2_jt_param_deriv jetCalc ((hAn τ hτ).1 a).2.1)
      have hsub_ev : (fun ε => deriv (fun u => y₁ ε u a - y₂ ε u a) τ) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => deriv (fun u => y₁ ε u a) τ - deriv (fun u => y₂ ε u a) τ := by
        filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually ((hAn τ hτ).1 a).1.eventually_analyticAt,
          (continuousAt_id.prodMk continuousAt_const).eventually ((hAn τ hτ).1 a).2.1.eventually_analyticAt] with ε h1ε h2ε
        exact deriv_sub (c2_slice_snd h1ε).differentiableAt (c2_slice_snd h2ε).differentiableAt
      rw [c2_jt_congr jetCalc (k + 1) hsub_ev, c2_jt_sub jetCalc (k + 1) hdy1A hdy2A,
        htrunc_le (hdy τ hτ a).1, htrunc_le (hdy τ hτ a).2,
        c2_jt_mul jetCalc (k + 1) (c2_slice_eps (hAn τ hτ).2.1) (c2_slice_eps ((hAn τ hτ).1 a).2.2.1),
        c2_jt_mul jetCalc (k + 1) (c2_slice_eps (hAn τ hτ).2.1) (c2_slice_eps ((hAn τ hτ).1 a).2.2.2),
        hv_eq τ hτ a, sub_self]
  rw [c2_jt_sub jetCalc (k + 1) (c2_slice_eps ((hAn t ht).1 a).1)
    (c2_slice_eps ((hAn t ht).1 a).2.1)] at hy_diff
  exact ⟨sub_eq_zero.mp hy_diff, hv_eq t ht a⟩

private theorem c2_geodesic_ode_unique_mod
    (cocycle : T_5_4_strict_bundle_transport_cocycle_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {U : Set ℂ} {t₀ : ℂ} {η ρ₀ : ℝ}
    {g_off : ℂ → MetricField} {y₁ y₂ v₁ v₂ : ℂ → ℂ → MPt} {s' : ℂ → ℂ → ℂ}
    (hUo : IsOpen U) (hUp : IsPreconnected U) (ht₀ : t₀ ∈ U) (hη : 0 < η)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀))
    (hg0 : ∀ y ∈ ball (0 : Point) ρ₀, g_off 0 y = FixedTangent.metric)
    (hAn : ∀ t ∈ U, (∀ a : Index,
        AnalyticAt ℂ (fun p : ℂ × ℂ => y₁ p.1 p.2 a) (0, t) ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => y₂ p.1 p.2 a) (0, t) ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => v₁ p.1 p.2 a) (0, t) ∧
        AnalyticAt ℂ (fun p : ℂ × ℂ => v₂ p.1 p.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun p : ℂ × ℂ => s' p.1 p.2) (0, t) ∧
      y₁ 0 t ∈ ball (0 : Point) ρ₀ ∧ y₂ 0 t ∈ ball (0 : Point) ρ₀)
    (hdy : ∀ t ∈ U, ∀ a : Index,
      jetTrunc N (fun ε => deriv (fun τ => y₁ ε τ a) t) = jetTrunc N (fun ε => s' ε t * v₁ ε t a) ∧
      jetTrunc N (fun ε => deriv (fun τ => y₂ ε τ a) t) = jetTrunc N (fun ε => s' ε t * v₂ ε t a))
    (hdv : ∀ t ∈ U, ∀ m : Index,
      jetTrunc N (fun ε => deriv (fun τ => v₁ ε τ m) t +
        s' ε t * christoffelAction (g_off ε) (y₁ ε t) (v₁ ε t) (v₁ ε t) m) = 0 ∧
      jetTrunc N (fun ε => deriv (fun τ => v₂ ε τ m) t +
        s' ε t * christoffelAction (g_off ε) (y₂ ε t) (v₂ ε t) (v₂ ε t) m) = 0)
    (hinit : ∀ a : Index,
      jetTrunc N (fun ε => y₁ ε t₀ a) = jetTrunc N (fun ε => y₂ ε t₀ a) ∧
      jetTrunc N (fun ε => v₁ ε t₀ a) = jetTrunc N (fun ε => v₂ ε t₀ a)) :
    ∀ t ∈ U, ∀ a : Index,
      jetTrunc N (fun ε => y₁ ε t a) = jetTrunc N (fun ε => y₂ ε t a) ∧
      jetTrunc N (fun ε => v₁ ε t a) = jetTrunc N (fun ε => v₂ ε t a) := by
  suffices hind : ∀ k : ℕ, k ≤ N → ∀ t ∈ U, ∀ a : Index,
      jetTrunc k (fun ε => y₁ ε t a) = jetTrunc k (fun ε => y₂ ε t a) ∧
      jetTrunc k (fun ε => v₁ ε t a) = jetTrunc k (fun ε => v₂ ε t a) from hind N le_rfl
  intro k
  induction k with
  | zero => intro _; exact c2_ode_step_zero cocycle jetCalc hUo hUp ht₀ hη hgA hg0 hAn hdy hdv hinit
  | succ k ih =>
    intro hk1
    exact c2_ode_step_succ cocycle jetCalc hk1 hUo hUp ht₀ hη hgA hg0 hAn hdy hdv hinit
      (ih (Nat.le_of_succ_le hk1))

private theorem c2_y1_v1_null_raw
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {r : ℝ} {g_aux g_raw : ℂ → MetricField} {σ : ℂ → MPt → ℂ} {x v : ℂ → MPt}
    (hx0_r : x 0 ∈ ball (0 : MPt) r)
    (hxA : ∀ c : Index, AnalyticAt ℂ (fun ε => x ε c) 0)
    (hvA : ∀ c : Index, AnalyticAt ℂ (fun ε => v ε c) 0)
    (hauxA : ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => g_aux v.1 v.2 a b) (0, x 0))
    (hrawA : ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => g_raw v.1 v.2 a b) (0, x 0))
    (hσA : AnalyticAt ℂ (fun v : ℂ × MPt => σ v.1 v.2) (0, x 0))
    (hσ0 : σ 0 (x 0) ≠ 0)
    (hauxCong : ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      jetTrunc N (fun ε => g_aux ε y a b) = jetTrunc N (fun ε => σ ε y ^ 2 * g_raw ε y a b))
    (hnull_aux : jetTrunc N (fun ε => metricPair (g_aux ε (x ε)) (v ε) (v ε)) = 0) :
    jetTrunc N (fun ε => metricPair (g_raw ε (x ε)) (v ε) (v ε)) = 0 := by
  have hxp : AnalyticAt ℂ x 0 := AnalyticAt.pi hxA
  have hσ_e : AnalyticAt ℂ (fun ε => σ ε (x ε)) 0 := c2_comp hσA (analyticAt_id.prod hxp)
  have hσ2_e : AnalyticAt ℂ (fun ε => σ ε (x ε) ^ 2) 0 :=
    (hσ_e.fun_mul hσ_e).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
  have hg_conf_an : ∀ p q : Index, AnalyticAt ℂ (fun w : ℂ × MPt => σ w.1 w.2 ^ 2 * g_raw w.1 w.2 p q) (0, x 0) :=
    fun p q => ((hσA.fun_mul hσA).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)).fun_mul (hrawA p q)
  have hg_raw_e : ∀ p q : Index, AnalyticAt ℂ (fun ε => g_raw ε (x ε) p q) 0 := fun p q =>
    c2_comp (hrawA p q) (analyticAt_id.prod hxp)
  have hg_aux_e : ∀ p q : Index, AnalyticAt ℂ (fun ε => g_aux ε (x ε) p q) 0 := fun p q =>
    c2_comp (hauxA p q) (analyticAt_id.prod hxp)
  have hmp_raw_e : AnalyticAt ℂ (fun ε => metricPair (g_raw ε (x ε)) (v ε) (v ε)) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      (hvA p).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun q _ => (hg_raw_e p q).fun_mul (hvA q))
  have haux_at : ∀ p q : Index,
      jetTrunc N (fun ε => g_aux ε (x ε) p q) =
        jetTrunc N (fun ε => σ ε (x ε) ^ 2 * g_raw ε (x ε) p q) := fun p q =>
    compCong Index N (fun w => g_aux w.1 w.2 p q) (fun w => σ w.1 w.2 ^ 2 * g_raw w.1 w.2 p q)
      x x hxp hxp (hauxA p q) (hg_conf_an p q)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_r) fun y hy => hauxCong y hy p q) rfl
  have hmp_eq : jetTrunc N (fun ε => metricPair (g_aux ε (x ε)) (v ε) (v ε)) =
      jetTrunc N (fun ε => σ ε (x ε) ^ 2 * metricPair (g_raw ε (x ε)) (v ε) (v ε)) := by
    have hrhs : (fun ε => σ ε (x ε) ^ 2 * metricPair (g_raw ε (x ε)) (v ε) (v ε)) =
        fun ε => ∑ p : Index, v ε p * ∑ q : Index, (σ ε (x ε) ^ 2 * g_raw ε (x ε) p q) * v ε q :=
      funext fun ε => by
        simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hrhs]
    simp only [metricPair, dotProduct, Matrix.mulVec]
    rw [c2_jt_sum jetCalc N Finset.univ _ (fun p _ => (hvA p).fun_mul
          (Finset.analyticAt_fun_sum Finset.univ fun q _ => (hg_aux_e p q).fun_mul (hvA q))),
      c2_jt_sum jetCalc N Finset.univ _ (fun p _ => (hvA p).fun_mul
          (Finset.analyticAt_fun_sum Finset.univ fun q _ => (hσ2_e.fun_mul (hg_raw_e p q)).fun_mul (hvA q)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [c2_jt_mul jetCalc N (hvA p) (Finset.analyticAt_fun_sum Finset.univ fun q _ => (hg_aux_e p q).fun_mul (hvA q)),
      c2_jt_mul jetCalc N (hvA p) (Finset.analyticAt_fun_sum Finset.univ fun q _ =>
        (hσ2_e.fun_mul (hg_raw_e p q)).fun_mul (hvA q))]
    congr 1
    rw [c2_jt_sum jetCalc N Finset.univ _ (fun q _ => (hg_aux_e p q).fun_mul (hvA q)),
      c2_jt_sum jetCalc N Finset.univ _ (fun q _ => (hσ2_e.fun_mul (hg_raw_e p q)).fun_mul (hvA q))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [c2_jt_mul jetCalc N (hg_aux_e p q) (hvA q),
      c2_jt_mul jetCalc N (hσ2_e.fun_mul (hg_raw_e p q)) (hvA q), haux_at p q]
  have hmul0 : jetTrunc N (fun ε => σ ε (x ε) ^ 2) *
      jetTrunc N (fun ε => metricPair (g_raw ε (x ε)) (v ε) (v ε)) = 0 := by
    rw [← c2_jt_mul jetCalc N hσ2_e hmp_raw_e, ← hmp_eq, hnull_aux]
  have hinv := (c2_jt_inv_mul jetCalc N hσ2_e (pow_ne_zero 2 hσ0)).1
  calc jetTrunc N (fun ε => metricPair (g_raw ε (x ε)) (v ε) (v ε))
      = (jetTrunc N (fun ε => (σ ε (x ε) ^ 2)⁻¹) * jetTrunc N (fun ε => σ ε (x ε) ^ 2)) *
          jetTrunc N (fun ε => metricPair (g_raw ε (x ε)) (v ε) (v ε)) := by rw [hinv, one_mul]
    _ = 0 := by rw [mul_assoc, hmul0, mul_zero]

private theorem c2_ring_neg_mul_inv {R : Type*} [CommRing R] {a b c d : R}
    (h1 : b = -a * c) (h2 : c * d = 1) : a = -(b * d) := by
  rw [h1, neg_mul, neg_mul, neg_neg, mul_assoc, h2, mul_one]

private theorem c2_complex_inv_sq_deriv {c a da : ℂ} (ha : a ≠ 0) :
    c * ((-da / a ^ 2) * a⁻¹ + a⁻¹ * (-da / a ^ 2)) = -(2 * (da / a)) * (c * a⁻¹ ^ 2) := by
  field_simp [ha]
  ring

private theorem c2_y1_v1_log_sigma_hds
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {U : Set ℂ} {t : ℂ} {F G : ℂ × ℂ → ℂ}
    (hUo : IsOpen U) (ht : t ∈ U)
    (hF : AnalyticAt ℂ F (0, t)) (hG : AnalyticAt ℂ G (0, t))
    (heq : ∀ τ ∈ U, jetTrunc N (fun ε => F (ε, τ)) = jetTrunc N (fun ε => G (ε, τ))) :
    jetTrunc N (fun ε => deriv (fun u => F (ε, u)) t) =
      jetTrunc N (fun ε => deriv (fun u => G (ε, u)) t) := by
  rw [c2_jt_eq_iff jetCalc N]
  intro k hk
  rw [← c2_jt_param_taylor_deriv jetCalc hF k, ← c2_jt_param_taylor_deriv jetCalc hG k]
  exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hUo.mem_nhds ht) fun τ hτ =>
    (c2_jt_eq_iff jetCalc N _ _).1 (heq τ hτ) k hk)

private theorem c2_y1_v1_log_sigma_ev
    {t : ℂ} {σx : ℂ → ℂ → ℂ} {c_slope : ℂ → ℂ}
    (hσ_xt : AnalyticAt ℂ (fun p : ℂ × ℂ => σx p.1 p.2) (0, t))
    (hσ_ne0 : σx 0 t ≠ 0) :
    (fun ε => deriv (fun u => c_slope ε * (σx ε u)⁻¹ ^ 2) t) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => -(2 * (deriv (fun u => σx ε u) t / σx ε t)) * (c_slope ε * (σx ε t)⁻¹ ^ 2) := by
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hσ_xt.eventually_analyticAt,
    (c2_slice_eps hσ_xt).continuousAt.eventually_ne hσ_ne0] with ε hσε hσ0ε
  have hf : HasDerivAt (fun u => σx ε u) (deriv (fun u => σx ε u) t) t :=
    (c2_slice_snd hσε).differentiableAt.hasDerivAt
  have hmul := ((hf.inv hσ0ε).mul (hf.inv hσ0ε)).const_mul (c_slope ε)
  have hsq : (fun u => c_slope ε * (σx ε u)⁻¹ ^ 2) =
      fun y => c_slope ε * ((fun u => σx ε u)⁻¹ * (fun u => σx ε u)⁻¹) y :=
    funext fun u => by simp [sq]
  rw [hsq, hmul.deriv]
  exact c2_complex_inv_sq_deriv hσ0ε

private theorem c2_y1_v1_log_sigma_step1
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {U : Set ℂ} {t : ℂ} {σx s' : ℂ → ℂ → ℂ} {c_slope : ℂ → ℂ}
    (hUo : IsOpen U) (ht : t ∈ U)
    (hσ_xt : AnalyticAt ℂ (fun p : ℂ × ℂ => σx p.1 p.2) (0, t))
    (hσ_ne0 : σx 0 t ≠ 0)
    (hs'_an : AnalyticAt ℂ (fun p : ℂ × ℂ => s' p.1 p.2) (0, t))
    (hcA : AnalyticAt ℂ c_slope 0)
    (hs'_eq : ∀ τ ∈ U, jetTrunc N (fun ε => s' ε τ) = jetTrunc N (fun ε => c_slope ε * (σx ε τ)⁻¹ ^ 2)) :
    jetTrunc N (fun ε => deriv (fun u => s' ε u) t) =
      -jetTrunc N (fun ε => 2 * (deriv (fun u => σx ε u) t / σx ε t)) * jetTrunc N (fun ε => s' ε t) := by
  have hσinv2 : AnalyticAt ℂ (fun p : ℂ × ℂ => c_slope p.1 * (σx p.1 p.2)⁻¹ ^ 2) (0, t) :=
    (c2_comp hcA (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0, t))).fun_mul
      (((hσ_xt.fun_inv hσ_ne0).fun_mul (hσ_xt.fun_inv hσ_ne0)).congr (Filter.Eventually.of_forall fun _ => (sq _).symm))
  have hds'_eq := c2_y1_v1_log_sigma_hds jetCalc hUo ht hs'_an hσinv2 hs'_eq
  have hrhs_ev := c2_y1_v1_log_sigma_ev (c_slope := c_slope) hσ_xt hσ_ne0
  have hdσ_A : AnalyticAt ℂ (fun ε => deriv (fun u => σx ε u) t) 0 :=
    c2_slice_eps (c2_jt_param_deriv jetCalc hσ_xt)
  have hlogA : AnalyticAt ℂ (fun ε => 2 * (deriv (fun u => σx ε u) t / σx ε t)) 0 :=
    analyticAt_const.fun_mul (hdσ_A.fun_div (c2_slice_eps hσ_xt) hσ_ne0)
  have hrhsA : AnalyticAt ℂ (fun ε => c_slope ε * (σx ε t)⁻¹ ^ 2) 0 := c2_slice_eps hσinv2
  have h1 := c2_jt_congr jetCalc N hrhs_ev
  have h2 := c2_jt_mul jetCalc N hlogA.fun_neg hrhsA
  have h3 := c2_jt_neg jetCalc N hlogA
  rw [hds'_eq, h1, h2, h3]
  exact congrArg (-jetTrunc N (fun ε => 2 * (deriv (fun u => σx ε u) t / σx ε t)) * ·) (hs'_eq t ht).symm

private theorem c2_y1_v1_log_sigma
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {N : ℕ} {U : Set ℂ} {t : ℂ} {σx s' : ℂ → ℂ → ℂ} {c_slope : ℂ → ℂ}
    (hUo : IsOpen U) (ht : t ∈ U)
    (hσ_xt : AnalyticAt ℂ (fun p : ℂ × ℂ => σx p.1 p.2) (0, t))
    (hσ_ne0 : σx 0 t ≠ 0)
    (hs'_an : AnalyticAt ℂ (fun p : ℂ × ℂ => s' p.1 p.2) (0, t))
    (hs'_ne0 : s' 0 t ≠ 0)
    (hcA : AnalyticAt ℂ c_slope 0)
    (hs'_eq : ∀ τ ∈ U, jetTrunc N (fun ε => s' ε τ) = jetTrunc N (fun ε => c_slope ε * (σx ε τ)⁻¹ ^ 2)) :
    jetTrunc N (fun ε => 2 * (deriv (fun τ => σx ε τ) t / σx ε t)) =
      jetTrunc N (fun ε => -(deriv (fun τ => s' ε τ) t / s' ε t)) := by
  have hds'_eq2 := c2_y1_v1_log_sigma_step1 jetCalc hUo ht hσ_xt hσ_ne0 hs'_an hcA hs'_eq
  have hds'_A : AnalyticAt ℂ (fun ε => deriv (fun u => s' ε u) t) 0 :=
    c2_slice_eps (c2_jt_param_deriv jetCalc hs'_an)
  have hinv_s' := (c2_jt_inv_mul jetCalc N (c2_slice_eps hs'_an) hs'_ne0).2
  have hdiv_eq : (fun ε => -(deriv (fun τ => s' ε τ) t / s' ε t)) =
      fun ε => -(deriv (fun τ => s' ε τ) t * (s' ε t)⁻¹) := funext fun _ => by rw [div_eq_mul_inv]
  rw [hdiv_eq, c2_jt_neg jetCalc N (hds'_A.fun_mul ((c2_slice_eps hs'_an).fun_inv hs'_ne0)),
    c2_jt_mul jetCalc N hds'_A ((c2_slice_eps hs'_an).fun_inv hs'_ne0)]
  exact c2_ring_neg_mul_inv hds'_eq2 hinv_s'

private theorem c2_y1_v1_raw_acc
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {U : Set ℂ} {η r ρ₀ : ℝ}
    {g_aux g_raw g_off : ℂ → MetricField} {σ : ℂ → MPt → ℂ} {χ : ℂ → MPt → MPt}
    {x : ℂ → ℂ → MPt} {s : ℂ → ℂ → ℂ} {c_slope : ℂ → ℂ}
    (hUo : IsOpen U) (hη : 0 < η)
    (hgSym : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : Point) ρ₀, ∀ a b : Index, g_off ε y a b = g_off ε y b a)
    (hχA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => χ v.1 v.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) r))
    (hpb : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      g_raw ε y a b = pullback (χ ε) (g_off ε) y a b)
    (hrawDet : ∀ y ∈ ball (0 : MPt) r, (g_raw 0 y).det ≠ 0)
    (hauxA : ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => g_aux v.1 v.2 a b) (0, y))
    (hσA : ∀ y ∈ ball (0 : MPt) r, AnalyticAt ℂ (fun v : ℂ × MPt => σ v.1 v.2) (0, y) ∧ σ 0 y ≠ 0)
    (hauxCong : ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      jetTrunc N (fun ε => g_aux ε y a b) = jetTrunc N (fun ε => σ ε y ^ 2 * g_raw ε y a b))
    (hxsA : ∀ t ∈ U, (∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      x 0 t ∈ ball (0 : MPt) r ∧ χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀)
    (hcA : AnalyticAt ℂ c_slope 0) (hc0 : c_slope 0 ≠ 0)
    (hray : ∀ t ∈ U,
      jetTrunc N (fun ε => metricPair (g_aux ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 ∧
      (∀ m : Index, jetTrunc N (fun ε =>
        deriv (fun τ => deriv (x ε) τ m) t +
          christoffelAction (g_aux ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) = 0) ∧
      jetTrunc N (fun ε => deriv (s ε) t) =
        jetTrunc N (fun ε => c_slope ε * (σ ε (x ε t))⁻¹ ^ 2))
    (hg_raw_an_at : ∀ y₀ ∈ ball (0 : MPt) r, χ 0 y₀ ∈ ball (0 : Point) ρ₀ → ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g_raw p.1 p.2 a b) (0, y₀))
    {t : ℂ} (ht : t ∈ U) (a : Index) :
    let s' : ℂ → ℂ → ℂ := fun ε τ => deriv (s ε) τ
    jetTrunc N (fun ε => deriv (deriv (x ε)) t a +
      christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a) =
    jetTrunc N (fun ε => (deriv (s' ε) t / s' ε t) * deriv (x ε) t a) := by
  intro s'
  have hxt := hxsA t ht
  have hx0_r : x 0 t ∈ ball (0 : MPt) r := hxt.2.2.1
  have hχ0_ρ : χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀ := hxt.2.2.2
  have hs'_an : AnalyticAt ℂ (fun p : ℂ × ℂ => s' p.1 p.2) (0, t) := c2_jt_param_deriv jetCalc hxt.2.1
  have hs'_ne0 : s' 0 t ≠ 0 := by
    have h0 := (c2_jt_eq_iff jetCalc N _ _).1 (hray t ht).2.2 0 (Nat.zero_le N)
    simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at h0
    change s' 0 t = c_slope 0 * (σ 0 (x 0 t))⁻¹ ^ 2 at h0
    rw [h0]
    exact mul_ne_zero hc0 (pow_ne_zero 2 (inv_ne_zero (hσA (x 0 t) hx0_r).2))
  have hy₁_an : ∀ c : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => χ p.1 (x p.1 p.2) c) (0, t) := fun c =>
    c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _)
      (c2_comp (hχA (0, x 0 t) ⟨mem_ball_self hη, hx0_r⟩) (analyticAt_fst.prod (AnalyticAt.pi hxt.1)))
  have hdx_an : ∀ c : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (x p.1) p.2 c) (0, t) :=
    c2_param_deriv_pi_analyticAt jetCalc hxt.1
  let g_conf : ℂ → MetricField := fun ε y => (σ ε y ^ 2) • g_raw ε y
  have hσ_xt : AnalyticAt ℂ (fun p : ℂ × ℂ => σ p.1 (x p.1 p.2)) (0, t) :=
    c2_comp (hσA (x 0 t) hx0_r).1 (analyticAt_fst.prod (AnalyticAt.pi hxt.1))
  have hσ_ne0 : σ 0 (x 0 t) ≠ 0 := (hσA (x 0 t) hx0_r).2
  have hσ2_e : AnalyticAt ℂ (fun ε => σ ε (x ε t) ^ 2) 0 :=
    ((c2_slice_eps hσ_xt).fun_mul (c2_slice_eps hσ_xt)).congr (Filter.Eventually.of_forall fun _ => (sq _).symm)
  have hg_conf_an : ∀ p q : Index, AnalyticAt ℂ (fun v : ℂ × MPt => g_conf v.1 v.2 p q) (0, x 0 t) :=
    fun p q => (((hσA (x 0 t) hx0_r).1.fun_mul (hσA (x 0 t) hx0_r).1).congr
      (Filter.Eventually.of_forall fun _ => (sq _).symm)).fun_mul (hg_raw_an_at (x 0 t) hx0_r hχ0_ρ p q)
  have hdet_conf0 : (g_conf 0 (x 0 t)).det ≠ 0 := by
    change ((σ 0 (x 0 t) ^ 2) • g_raw 0 (x 0 t)).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hσ_ne0)) (hrawDet (x 0 t) hx0_r)
  have hdet_aux0 : (g_aux 0 (x 0 t)).det ≠ 0 := by
    have heq : g_aux 0 (x 0 t) = g_conf 0 (x 0 t) := Matrix.ext fun p q => by
      have h0 := (c2_jt_eq_iff jetCalc N _ _).1 (hauxCong (x 0 t) hx0_r p q) 0 (Nat.zero_le N)
      simpa [ampTaylorCoeff, iteratedDeriv_zero, g_conf] using h0
    rwa [heq]
  have hx_e : AnalyticAt ℂ (fun ε => x ε t) 0 := AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c)
  have hg_raw_e : ∀ p q : Index, AnalyticAt ℂ (fun ε => g_raw ε (x ε t) p q) 0 := fun p q =>
    c2_comp (hg_raw_an_at (x 0 t) hx0_r hχ0_ρ p q) (analyticAt_id.prod hx_e)
  have hmp_raw_e : AnalyticAt ℂ (fun ε => metricPair (g_raw ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      (c2_slice_eps (hdx_an p)).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun q _ =>
        (hg_raw_e p q).fun_mul (c2_slice_eps (hdx_an q)))
  have hnull_raw : jetTrunc N (fun ε => metricPair (g_raw ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 :=
    c2_y1_v1_null_raw jetCalc compCong hx0_r (fun c => c2_slice_eps (hxt.1 c))
      (fun c => c2_slice_eps (hdx_an c)) (hauxA (x 0 t) hx0_r) (hg_raw_an_at (x 0 t) hx0_r hχ0_ρ)
      (hσA (x 0 t) hx0_r).1 hσ_ne0 hauxCong (hray t ht).1
  have hlogσ : jetTrunc N (fun ε => 2 * (deriv (fun τ => σ ε (x ε τ)) t / σ ε (x ε t))) =
      jetTrunc N (fun ε => -(deriv (fun τ => s' ε τ) t / s' ε t)) :=
    c2_y1_v1_log_sigma jetCalc hUo ht hσ_xt hσ_ne0 hs'_an hs'_ne0 hcA fun τ hτ => (hray τ hτ).2.2
  have hconf_eq : jetTrunc N (fun ε => christoffelAction (g_aux ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a) =
      jetTrunc N (fun ε => christoffelAction (g_conf ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a) :=
    c2_jetTrunc_congr_christoffel_nhds jetCalc compCong
      (hauxA (x 0 t) hx0_r) hg_conf_an hdet_aux0 hdet_conf0
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_r) hauxCong)
      (fun c => c2_slice_eps (hxt.1 c)) (fun c => c2_slice_eps (hdx_an c)) a
  have hddx_ev : (fun ε => deriv (fun τ => deriv (x ε) τ a) t) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (deriv (x ε)) t a := by
    have hev_x : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun τ => x ε τ c) t := by
      rw [Filter.eventually_all]; intro c
      exact ((continuousAt_id.prodMk continuousAt_const).eventually (hxt.1 c).eventually_analyticAt).mono
        fun ε hε => c2_slice_snd hε
    filter_upwards [hev_x] with ε hxε
    exact (c2_hasDerivAt_pi (AnalyticAt.pi hxε).deriv.differentiableAt.hasDerivAt a).deriv
  have hddxA : AnalyticAt ℂ (fun ε => deriv (deriv (x ε)) t a) 0 :=
    (c2_slice_eps (c2_jt_param_deriv jetCalc (hdx_an a))).congr hddx_ev
  have hch_auxA : AnalyticAt ℂ (fun ε => christoffelAction (g_aux ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ => Finset.analyticAt_fun_sum Finset.univ fun q _ =>
      ((c2_comp_id_prod (c2_param_connection_analyticAt (hauxA (x 0 t) hx0_r) hdet_aux0 p q a)
        hx_e).fun_mul
        (c2_slice_eps (hdx_an p))).fun_mul (c2_slice_eps (hdx_an q))
  have hch_rawA : AnalyticAt ℂ (fun ε => christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ => Finset.analyticAt_fun_sum Finset.univ fun q _ =>
      ((c2_comp_id_prod (c2_param_connection_analyticAt (hg_raw_an_at (x 0 t) hx0_r hχ0_ρ) (hrawDet (x 0 t) hx0_r) p q a)
        hx_e).fun_mul
        (c2_slice_eps (hdx_an p))).fun_mul (c2_slice_eps (hdx_an q))
  have hconf_exp : (fun ε => christoffelAction (g_conf ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a +
        (2 * (deriv (fun τ => σ ε (x ε τ)) t / σ ε (x ε t))) * deriv (x ε) t a -
        (∑ n : Index, (g_raw ε (x ε t))⁻¹ a n * (coordPartial n (σ ε) (x ε t) / σ ε (x ε t))) *
          metricPair (g_raw ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t) := by
    have hev_x : ∀ᶠ ε in 𝓝 (0 : ℂ), x ε t ∈ ball (0 : MPt) r ∧ χ ε (x ε t) ∈ ball (0 : Point) ρ₀ ∧
        ∀ c : Index, AnalyticAt ℂ (fun τ => x ε τ c) t := by
      have h1 := (AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c)).continuousAt.eventually (isOpen_ball.mem_nhds hx0_r)
      have h2 := (AnalyticAt.pi fun c => c2_slice_eps (hy₁_an c)).continuousAt.eventually (isOpen_ball.mem_nhds hχ0_ρ)
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun τ => x ε τ c) t := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk continuousAt_const).eventually (hxt.1 c).eventually_analyticAt).mono
          fun ε hε => c2_slice_snd hε
      filter_upwards [h1, h2, h3] with ε h1ε h2ε h3ε using ⟨h1ε, h2ε, h3ε⟩
    have hev_rawA : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q : Index,
        AnalyticAt ℂ (fun u => g_raw ε u p q) (x ε t) := by
      rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
      exact ((analyticAt_id.prod (AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c))).continuousAt.eventually
        (hg_raw_an_at (x 0 t) hx0_r hχ0_ρ p q).eventually_analyticAt).mono fun ε hε => c2_slice_snd hε
    have hev_σA : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (σ ε) (x ε t) ∧ σ ε (x ε t) ≠ 0 := by
      have h1 := ((analyticAt_id.prod (AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c))).continuousAt.eventually
        (hσA (x 0 t) hx0_r).1.eventually_analyticAt).mono fun ε hε => c2_slice_snd hε
      have h2 := (c2_slice_eps hσ_xt).continuousAt.eventually_ne hσ_ne0
      filter_upwards [h1, h2] with ε h1ε h2ε using ⟨h1ε, h2ε⟩
    have hev_det : ∀ᶠ ε in 𝓝 (0 : ℂ), (g_raw ε (x ε t)).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun ε => g_raw ε (x ε t)) hg_raw_e).continuousAt.eventually_ne
        (hrawDet (x 0 t) hx0_r)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη), hev_x, hev_rawA, hev_σA, hev_det] with
      ε hε ⟨hxr, hχρ, hxε⟩ hrawε ⟨hσε, hσ0ε⟩ hdetε
    have hsym_raw : ∀ p q : Index, g_raw ε (x ε t) p q = g_raw ε (x ε t) q p := fun p q => by
      rw [hpb ε hε (x ε t) hxr p q, hpb ε hε (x ε t) hxr q p]
      simp only [pullback, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hgSym ε hε (χ ε (x ε t)) hχρ c d]; ring
    have hcf := c2_conformal_christoffelAction (v := deriv (x ε) t)
      (fun p q => (hrawε p q).differentiableAt) hsym_raw hσε.differentiableAt hσ0ε hdetε a
    have hchain := (c2_chain_scalar_curve hσε.differentiableAt (AnalyticAt.pi hxε).differentiableAt).deriv
    simpa only [← hchain] using hcf
  have hlogA : AnalyticAt ℂ (fun ε => 2 * (deriv (fun τ => σ ε (x ε τ)) t / σ ε (x ε t))) 0 :=
    analyticAt_const.fun_mul ((c2_slice_eps (c2_jt_param_deriv jetCalc hσ_xt)).fun_div (c2_slice_eps hσ_xt) hσ_ne0)
  have hcoeffA : AnalyticAt ℂ (fun ε =>
      ∑ n : Index, (g_raw ε (x ε t))⁻¹ a n * (coordPartial n (σ ε) (x ε t) / σ ε (x ε t))) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component (fun ε => g_raw ε (x ε t)) hg_raw_e
        (hrawDet (x 0 t) hx0_r) a n).fun_mul
        ((c2_comp (c2_param_coordPartial_analyticAt (hσA (x 0 t) hx0_r).1 n)
          (analyticAt_id.prod (AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c)))).fun_div
          (c2_slice_eps hσ_xt) hσ_ne0)
  have hray_a := (hray t ht).2.1 a
  have hds'_A : AnalyticAt ℂ (fun ε => deriv (fun τ => s' ε τ) t) 0 :=
    c2_slice_eps (c2_jt_param_deriv jetCalc hs'_an)
  rw [c2_jt_add jetCalc N (c2_slice_eps (c2_jt_param_deriv jetCalc (hdx_an a))) hch_auxA,
    c2_jt_congr jetCalc N hddx_ev, hconf_eq, c2_jt_congr jetCalc N hconf_exp,
    c2_jt_sub jetCalc N (hch_rawA.fun_add (hlogA.fun_mul (c2_slice_eps (hdx_an a)))) (hcoeffA.fun_mul hmp_raw_e),
    c2_jt_mul jetCalc N hcoeffA hmp_raw_e, hnull_raw, mul_zero, sub_zero,
    c2_jt_add jetCalc N hch_rawA (hlogA.fun_mul (c2_slice_eps (hdx_an a))),
    c2_jt_mul jetCalc N hlogA (c2_slice_eps (hdx_an a)), hlogσ,
    c2_jt_neg jetCalc N (hds'_A.fun_div (c2_slice_eps hs'_an) hs'_ne0)] at hray_a
  have hgoal_eta : (fun ε => (deriv (s' ε) t / s' ε t) * deriv (x ε) t a) =
      fun ε => (deriv (fun τ => s' ε τ) t / s' ε t) * deriv (x ε) t a := rfl
  rw [hgoal_eta, c2_jt_add jetCalc N hddxA hch_rawA,
    c2_jt_mul jetCalc N (hds'_A.fun_div (c2_slice_eps hs'_an) hs'_ne0) (c2_slice_eps (hdx_an a))]
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_assoc, ← neg_mul, hray_a])

private theorem c2_y1_v1_ode
    (trLin : T_4_2_tractor_linear)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {U : Set ℂ} {η r ρ₀ : ℝ}
    {g_aux g_raw g_off : ℂ → MetricField} {σ : ℂ → MPt → ℂ} {χ : ℂ → MPt → MPt}
    {x : ℂ → ℂ → MPt} {s : ℂ → ℂ → ℂ} {c_slope : ℂ → ℂ}
    (hUo : IsOpen U) (hη : 0 < η)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀))
    (hgSym : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : Point) ρ₀, ∀ a b : Index, g_off ε y a b = g_off ε y b a)
    (hχA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => χ v.1 v.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) r))
    (hpb : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      g_raw ε y a b = pullback (χ ε) (g_off ε) y a b)
    (hrawDet : ∀ y ∈ ball (0 : MPt) r, (g_raw 0 y).det ≠ 0)
    (hauxA : ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => g_aux v.1 v.2 a b) (0, y))
    (hσA : ∀ y ∈ ball (0 : MPt) r, AnalyticAt ℂ (fun v : ℂ × MPt => σ v.1 v.2) (0, y) ∧ σ 0 y ≠ 0)
    (hauxCong : ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      jetTrunc N (fun ε => g_aux ε y a b) = jetTrunc N (fun ε => σ ε y ^ 2 * g_raw ε y a b))
    (hxsA : ∀ t ∈ U, (∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      x 0 t ∈ ball (0 : MPt) r ∧ χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀)
    (hcA : AnalyticAt ℂ c_slope 0) (hc0 : c_slope 0 ≠ 0)
    (hray : ∀ t ∈ U,
      jetTrunc N (fun ε => metricPair (g_aux ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 ∧
      (∀ m : Index, jetTrunc N (fun ε =>
        deriv (fun τ => deriv (x ε) τ m) t +
          christoffelAction (g_aux ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) = 0) ∧
      jetTrunc N (fun ε => deriv (s ε) t) =
        jetTrunc N (fun ε => c_slope ε * (σ ε (x ε t))⁻¹ ^ 2))
    (hJ_an_at : ∀ y₀ ∈ ball (0 : MPt) r, ∀ c d : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => jacobian (χ p.1) p.2 c d) (0, y₀))
    (hg_raw_an_at : ∀ y₀ ∈ ball (0 : MPt) r, χ 0 y₀ ∈ ball (0 : Point) ρ₀ → ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g_raw p.1 p.2 a b) (0, y₀))
    {t : ℂ} (ht : t ∈ U) :
    let y₁ : ℂ → ℂ → MPt := fun ε τ => χ ε (x ε τ)
    let s' : ℂ → ℂ → ℂ := fun ε τ => deriv (s ε) τ
    let v₁ : ℂ → ℂ → MPt := fun ε τ => (s' ε τ)⁻¹ • deriv (y₁ ε) τ
    (∀ a : Index, jetTrunc N (fun ε => deriv (fun τ => y₁ ε τ a) t) =
      jetTrunc N (fun ε => s' ε t * v₁ ε t a)) ∧
    (∀ m : Index, jetTrunc N (fun ε => deriv (fun τ => v₁ ε τ m) t +
      s' ε t * christoffelAction (g_off ε) (y₁ ε t) (v₁ ε t) (v₁ ε t) m) = 0) := by
  intro y₁ s' v₁
  have hxt := hxsA t ht
  have hx0_r : x 0 t ∈ ball (0 : MPt) r := hxt.2.2.1
  have hχ0_ρ : χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀ := hxt.2.2.2
  have hs'_an : AnalyticAt ℂ (fun p : ℂ × ℂ => s' p.1 p.2) (0, t) := c2_jt_param_deriv jetCalc hxt.2.1
  have hs'_ne0 : s' 0 t ≠ 0 := by
    have h0 := (c2_jt_eq_iff jetCalc N _ _).1 (hray t ht).2.2 0 (Nat.zero_le N)
    simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at h0
    change s' 0 t = c_slope 0 * (σ 0 (x 0 t))⁻¹ ^ 2 at h0
    rw [h0]
    exact mul_ne_zero hc0 (pow_ne_zero 2 (inv_ne_zero (hσA (x 0 t) hx0_r).2))
  have hy₁_an : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => y₁ p.1 p.2 a) (0, t) := fun a =>
    c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).analyticAt _)
      (c2_comp (hχA (0, x 0 t) ⟨mem_ball_self hη, hx0_r⟩) (analyticAt_fst.prod (AnalyticAt.pi hxt.1)))
  have hdx_an : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (x p.1) p.2 a) (0, t) :=
    c2_param_deriv_pi_analyticAt jetCalc hxt.1
  have hdy₁_eq : ∀ a : Index, jetTrunc N (fun ε => deriv (fun τ => y₁ ε τ a) t) =
      jetTrunc N (fun ε => s' ε t * v₁ ε t a) := by
    intro a
    refine c2_jt_congr jetCalc N ?_
    have hev_s : ∀ᶠ ε in 𝓝 (0 : ℂ), s' ε t ≠ 0 := (c2_slice_eps hs'_an).continuousAt.eventually_ne hs'_ne0
    have hev_y : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun τ => y₁ ε τ c) t := by
      rw [Filter.eventually_all]; intro c
      exact ((continuousAt_id.prodMk continuousAt_const).eventually (hy₁_an c).eventually_analyticAt).mono
        fun ε hε => c2_slice_snd hε
    filter_upwards [hev_s, hev_y] with ε hsε hyε
    have hd := (c2_hasDerivAt_pi (AnalyticAt.pi hyε).differentiableAt.hasDerivAt a).deriv
    change deriv (fun τ => y₁ ε τ a) t = s' ε t * ((s' ε t)⁻¹ * deriv (y₁ ε) t a)
    rw [hd, mul_inv_cancel_left₀ hsε]
  refine ⟨hdy₁_eq, fun m => ?_⟩
  have hraw_acc : ∀ a : Index,
      jetTrunc N (fun ε => deriv (deriv (x ε)) t a +
        christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a) =
      jetTrunc N (fun ε => (deriv (s' ε) t / s' ε t) * deriv (x ε) t a) := fun a =>
    c2_y1_v1_raw_acc jetCalc compCong hUo hη hgSym hχA hpb hrawDet hauxA hσA hauxCong hxsA hcA hc0 hray
      hg_raw_an_at ht a
  have hdv1_ev : (fun ε => deriv (fun τ => v₁ ε τ m) t +
      s' ε t * christoffelAction (g_off ε) (y₁ ε t) (v₁ ε t) (v₁ ε t) m) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => (s' ε t)⁻¹ * ((p59FderivMatrix (χ ε) (x ε t)).mulVec
        (deriv (deriv (x ε)) t + christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t)) m -
        (deriv (s' ε) t / s' ε t) * (p59FderivMatrix (χ ε) (x ε t)).mulVec (deriv (x ε) t) m) := by
    have hev_s' : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (s' ε) t ∧ s' ε t ≠ 0 := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hs'_an.eventually_analyticAt,
        (c2_slice_eps hs'_an).continuousAt.eventually_ne hs'_ne0] with ε h1 h2 using ⟨c2_slice_snd h1, h2⟩
    have hev_x : ∀ᶠ ε in 𝓝 (0 : ℂ), x ε t ∈ ball (0 : MPt) r ∧ χ ε (x ε t) ∈ ball (0 : Point) ρ₀ ∧
        AnalyticAt ℂ (x ε) t := by
      have h1 := (AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c)).continuousAt.eventually (isOpen_ball.mem_nhds hx0_r)
      have h2 := (AnalyticAt.pi fun c => c2_slice_eps (hy₁_an c)).continuousAt.eventually (isOpen_ball.mem_nhds hχ0_ρ)
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun τ => x ε τ c) t := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk continuousAt_const).eventually (hxt.1 c).eventually_analyticAt).mono
          fun ε hε => c2_slice_snd hε
      filter_upwards [h1, h2, h3] with ε h1ε h2ε h3ε using ⟨h1ε, h2ε, AnalyticAt.pi h3ε⟩
    have hev_y1 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (y₁ ε) t := by
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun τ => y₁ ε τ c) t := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk continuousAt_const).eventually (hy₁_an c).eventually_analyticAt).mono
          fun ε hε => c2_slice_snd hε
      exact h3.mono fun ε hε => AnalyticAt.pi hε
    have hev_det : ∀ᶠ ε in 𝓝 (0 : ℂ), (g_raw ε (x ε t)).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun ε => g_raw ε (x ε t))
        (fun p q => c2_comp (hg_raw_an_at (x 0 t) hx0_r hχ0_ρ p q)
          (analyticAt_id.prod (AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c))))).continuousAt.eventually_ne
        (hrawDet (x 0 t) hx0_r)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη), hev_s', hev_x, hev_y1, hev_det] with
      ε hε ⟨hs'ε, hs'0ε⟩ ⟨hxr, hχρ, hxε⟩ hy1ε hdetε
    have hpf := c2_isometry_pushforward trLin jetCalc 0 (g_off ε) (g_raw ε) (χ ε) (x ε) t
      (c2_slice_snd (hχA (ε, x ε t) ⟨hε, hxr⟩))
      (fun p q => c2_slice_snd (hgA p q (ε, χ ε (x ε t)) ⟨hε, hχρ⟩))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hχρ) (hgSym ε hε))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hxr) (hpb ε hε)) hdetε hxε
    have hdv1_d : HasDerivAt (fun τ => v₁ ε τ m)
        (-(deriv (s' ε) t / s' ε t ^ 2) * deriv (y₁ ε) t m + (s' ε t)⁻¹ * deriv (deriv (y₁ ε)) t m) t := by
      have hd1 : HasDerivAt (fun τ => (s' ε τ)⁻¹) (-(deriv (s' ε) t) / s' ε t ^ 2) t :=
        hs'ε.differentiableAt.hasDerivAt.inv hs'0ε
      have hd2 : HasDerivAt (fun τ => deriv (y₁ ε) τ m) (deriv (deriv (y₁ ε)) t m) t :=
        c2_hasDerivAt_pi hy1ε.deriv.differentiableAt.hasDerivAt m
      exact (hd1.mul hd2).congr_deriv (by ring)
    have hch_scale : christoffelAction (g_off ε) (y₁ ε t) (deriv (y₁ ε) t) (deriv (y₁ ε) t) m =
        s' ε t ^ 2 * christoffelAction (g_off ε) (y₁ ε t) (v₁ ε t) (v₁ ε t) m := by
      have hv_eq : deriv (y₁ ε) t = s' ε t • v₁ ε t := by
        funext c; change deriv (y₁ ε) t c = s' ε t * ((s' ε t)⁻¹ * deriv (y₁ ε) t c)
        rw [mul_inv_cancel_left₀ hs'0ε]
      rw [hv_eq]
      simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hgeo_m := congrFun hpf.2.1 m
    simp only [Pi.add_apply] at hgeo_m
    have hdy_eq : deriv (y₁ ε) t m = (p59FderivMatrix (χ ε) (x ε t)).mulVec (deriv (x ε) t) m :=
      congrFun hpf.1.deriv m
    rw [hdv1_d.deriv, hdy_eq]
    have hge : deriv (deriv (y₁ ε)) t m =
        (p59FderivMatrix (χ ε) (x ε t)).mulVec
          (deriv (deriv (x ε)) t + christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t)) m -
        s' ε t ^ 2 * christoffelAction (g_off ε) (y₁ ε t) (v₁ ε t) (v₁ ε t) m := by
      have h1 : deriv (deriv (y₁ ε)) t m + s' ε t ^ 2 * christoffelAction (g_off ε) (y₁ ε t) (v₁ ε t) (v₁ ε t) m =
          (p59FderivMatrix (χ ε) (x ε t)).mulVec
            (deriv (deriv (x ε)) t + christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t)) m := by
        rw [← hch_scale]; exact hgeo_m
      exact eq_sub_of_add_eq h1
    rw [hge]; field_simp [hs'0ε]; ring
  have hJ_e : ∀ a : Index, AnalyticAt ℂ (fun ε => p59FderivMatrix (χ ε) (x ε t) m a) 0 := fun a =>
    (c2_comp (hJ_an_at (x 0 t) hx0_r m a)
      (analyticAt_id.prod (AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c)))).congr
      (Filter.Eventually.of_forall fun ε =>
        congrArg (fun M : Matrix Index Index ℂ => M m a) (c2_p59FderivMatrix_eq_jacobian (χ ε) (x ε t)))
  have hacc_e : ∀ a : Index, AnalyticAt ℂ (fun ε =>
      deriv (deriv (x ε)) t a + christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a) 0 := by
    intro a
    have hddx_ev : (fun ε => deriv (fun τ => deriv (x ε) τ a) t) =ᶠ[𝓝 (0 : ℂ)] fun ε => deriv (deriv (x ε)) t a := by
      have hev_x : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun τ => x ε τ c) t := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk continuousAt_const).eventually (hxt.1 c).eventually_analyticAt).mono
          fun ε hε => c2_slice_snd hε
      filter_upwards [hev_x] with ε hxε
      exact (c2_hasDerivAt_pi (AnalyticAt.pi hxε).deriv.differentiableAt.hasDerivAt a).deriv
    exact ((c2_slice_eps (c2_jt_param_deriv jetCalc (hdx_an a))).congr hddx_ev).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun p _ => Finset.analyticAt_fun_sum Finset.univ fun q _ =>
        ((c2_comp (c2_param_connection_analyticAt (hg_raw_an_at (x 0 t) hx0_r hχ0_ρ) (hrawDet (x 0 t) hx0_r) p q a)
          (analyticAt_id.prod (AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c)))).fun_mul
          (c2_slice_eps (hdx_an p))).fun_mul (c2_slice_eps (hdx_an q)))
  have hrat_e : AnalyticAt ℂ (fun ε => deriv (s' ε) t / s' ε t) 0 :=
    (c2_slice_eps (c2_jt_param_deriv jetCalc hs'_an)).fun_div (c2_slice_eps hs'_an) hs'_ne0
  have hmul1_e : AnalyticAt ℂ (fun ε => (p59FderivMatrix (χ ε) (x ε t)).mulVec
      (deriv (deriv (x ε)) t + christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t)) m) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ => (hJ_e a).fun_mul (hacc_e a)
  have hmul2_e : AnalyticAt ℂ (fun ε =>
      (deriv (s' ε) t / s' ε t) * (p59FderivMatrix (χ ε) (x ε t)).mulVec (deriv (x ε) t) m) 0 :=
    hrat_e.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun a _ => (hJ_e a).fun_mul (c2_slice_eps (hdx_an a)))
  have hsinv_e : AnalyticAt ℂ (fun ε => (s' ε t)⁻¹) 0 := (c2_slice_eps hs'_an).inv hs'_ne0
  rw [c2_jt_congr jetCalc N hdv1_ev,
    c2_jt_mul jetCalc N hsinv_e (hmul1_e.fun_sub hmul2_e),
    c2_jt_sub jetCalc N hmul1_e hmul2_e]
  have hcancel : jetTrunc N (fun ε => (p59FderivMatrix (χ ε) (x ε t)).mulVec
        (deriv (deriv (x ε)) t + christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t)) m) =
      jetTrunc N (fun ε => (deriv (s' ε) t / s' ε t) * (p59FderivMatrix (χ ε) (x ε t)).mulVec (deriv (x ε) t) m) := by
    have hre : (fun ε => (deriv (s' ε) t / s' ε t) * (p59FderivMatrix (χ ε) (x ε t)).mulVec (deriv (x ε) t) m) =
        fun ε => ∑ a : Index, p59FderivMatrix (χ ε) (x ε t) m a * ((deriv (s' ε) t / s' ε t) * deriv (x ε) t a) :=
      funext fun ε => by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    rw [hre]
    show jetTrunc N (fun ε => ∑ a : Index, p59FderivMatrix (χ ε) (x ε t) m a *
        (deriv (deriv (x ε)) t a + christoffelAction (g_raw ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) a)) = _
    rw [c2_jt_sum jetCalc N Finset.univ _ (fun a _ => (hJ_e a).fun_mul (hacc_e a)),
      c2_jt_sum jetCalc N Finset.univ _ (fun a _ => (hJ_e a).fun_mul (hrat_e.fun_mul (c2_slice_eps (hdx_an a))))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [c2_jt_mul jetCalc N (hJ_e a) (hacc_e a),
      c2_jt_mul jetCalc N (hJ_e a) (hrat_e.fun_mul (c2_slice_eps (hdx_an a))), hraw_acc a]
  rw [hcancel, sub_self, mul_zero]

private theorem c2_conformal_null_geodesic_match
    (trLin : T_4_2_tractor_linear)
    (cocycle : T_5_4_strict_bundle_transport_cocycle_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    (N : ℕ) (U : Set ℂ) (t₀ : ℂ) (η r ρ₀ R_hit T_hit : ℝ)
    (g_aux g_raw g_off : ℂ → MetricField) (σ : ℂ → MPt → ℂ) (χ : ℂ → MPt → MPt)
    (γ_hit : ℂ → Point → Point → ℂ → Point)
    (x : ℂ → ℂ → MPt) (s : ℂ → ℂ → ℂ) (y_star k_star : ℂ → MPt) (c_slope v_scale : ℂ → ℂ)
    (hUo : IsOpen U) (hUp : IsPreconnected U) (ht₀ : t₀ ∈ U)
    (hη : 0 < η) (hr : 0 < r) (hR : 0 < R_hit) (hRρ : R_hit < ρ₀) (hT : 0 < T_hit)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀))
    (hg0 : ∀ y ∈ ball (0 : Point) ρ₀, g_off 0 y = FixedTangent.metric)
    (hgSym : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : Point) ρ₀, ∀ a b : Index, g_off ε y a b = g_off ε y b a)
    (hGeo : ∀ ε ∈ ball (0 : ℂ) η, IsGeodesicFlowOn (g_off ε) R_hit 5 T_hit (γ_hit ε))
    (hγA : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hχA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => χ v.1 v.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) r))
    (hpb : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      g_raw ε y a b = pullback (χ ε) (g_off ε) y a b)
    (hrawDet : ∀ y ∈ ball (0 : MPt) r, (g_raw 0 y).det ≠ 0)
    (hauxA : ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => g_aux v.1 v.2 a b) (0, y))
    (hσA : ∀ y ∈ ball (0 : MPt) r, AnalyticAt ℂ (fun v : ℂ × MPt => σ v.1 v.2) (0, y) ∧ σ 0 y ≠ 0)
    (hauxCong : ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      jetTrunc N (fun ε => g_aux ε y a b) = jetTrunc N (fun ε => σ ε y ^ 2 * g_raw ε y a b))
    (hxsA : ∀ t ∈ U, (∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      x 0 t ∈ ball (0 : MPt) r ∧ χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀ ∧ s 0 t ∈ ball (0 : ℂ) T_hit)
    (hykA : ∀ a : Index, AnalyticAt ℂ (fun ε => y_star ε a) 0 ∧ AnalyticAt ℂ (fun ε => k_star ε a) 0)
    (hy0 : ‖y_star 0‖ < R_hit) (hk0 : ‖k_star 0‖ < 5)
    (hcA : AnalyticAt ℂ c_slope 0) (hc0 : c_slope 0 ≠ 0)
    (hvA : AnalyticAt ℂ v_scale 0) (hv0 : v_scale 0 ≠ 0)
    (hray : ∀ t ∈ U,
      jetTrunc N (fun ε => metricPair (g_aux ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 ∧
      (∀ m : Index, jetTrunc N (fun ε =>
        deriv (fun τ => deriv (x ε) τ m) t +
          christoffelAction (g_aux ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) = 0) ∧
      jetTrunc N (fun ε => deriv (s ε) t) =
        jetTrunc N (fun ε => c_slope ε * (σ ε (x ε t))⁻¹ ^ 2))
    (hs0 : jetTrunc N (fun ε => s ε t₀) = 0)
    (hyInit : ∀ a : Index, jetTrunc N (fun ε => χ ε (x ε t₀) a) = jetTrunc N (fun ε => y_star ε a))
    (hdyInit : ∀ a : Index, jetTrunc N (fun ε => deriv (fun τ => χ ε (x ε τ)) t₀ a) =
      jetTrunc N (fun ε => v_scale ε * k_star ε a))
    (hdsInit : jetTrunc N (fun ε => deriv (s ε) t₀) = jetTrunc N v_scale) :
    ∀ t ∈ U, ∀ a : Index,
      jetTrunc N (fun ε => χ ε (x ε t) a) =
        jetTrunc N (fun ε => γ_hit ε (y_star ε) (k_star ε) (s ε t) a) ∧
      jetTrunc N (fun ε => deriv (fun τ => χ ε (x ε τ)) t a) =
        jetTrunc N (fun ε => deriv (s ε) t * deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t) a) := by
  let _ := hr; let _ := hR
  let y₁ : ℂ → ℂ → MPt := fun ε t => χ ε (x ε t)
  let y₂ : ℂ → ℂ → MPt := fun ε t => γ_hit ε (y_star ε) (k_star ε) (s ε t)
  let s' : ℂ → ℂ → ℂ := fun ε t => deriv (s ε) t
  let v₁ : ℂ → ℂ → MPt := fun ε t => (s' ε t)⁻¹ • deriv (y₁ ε) t
  let v₂ : ℂ → ℂ → MPt := fun ε t => deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t)
  have hs'_an : ∀ t ∈ U, AnalyticAt ℂ (fun p : ℂ × ℂ => s' p.1 p.2) (0, t) :=
    fun t ht => c2_jt_param_deriv jetCalc (hxsA t ht).2.1
  have hs'_ne0 : ∀ t ∈ U, s' 0 t ≠ 0 := by
    intro t ht
    have h0 := (c2_jt_eq_iff jetCalc N _ _).1 (hray t ht).2.2 0 (Nat.zero_le N)
    simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at h0
    change s' 0 t = c_slope 0 * (σ 0 (x 0 t))⁻¹ ^ 2 at h0
    rw [h0]
    exact mul_ne_zero hc0 (pow_ne_zero 2 (inv_ne_zero (hσA (x 0 t) (hxsA t ht).2.2.1).2))
  have hy₁_an : ∀ t ∈ U, ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => y₁ p.1 p.2 a) (0, t) := fun t ht a =>
    c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).analyticAt _)
      (c2_comp (hχA (0, x 0 t) ⟨mem_ball_self hη, (hxsA t ht).2.2.1⟩)
        (analyticAt_fst.prod (AnalyticAt.pi (hxsA t ht).1)))
  have hγ_u_an : ∀ u ∈ ball (0 : ℂ) T_hit, ∀ a : Index,
      AnalyticAt ℂ (fun p : ℂ × ℂ => γ_hit p.1 (y_star p.1) (k_star p.1) p.2 a) (0, u) := by
    intro u hu a
    have hdom : ((0 : ℂ), (y_star 0, k_star 0, u)) ∈ ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit :=
      ⟨mem_ball_self hη, hy0, hk0, mem_ball_zero_iff.mp hu⟩
    have hyA : AnalyticAt ℂ (fun p : ℂ × ℂ => y_star p.1) (0, u) :=
      c2_comp (AnalyticAt.pi fun c => (hykA c).1) (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0, u))
    have hkA : AnalyticAt ℂ (fun p : ℂ × ℂ => k_star p.1) (0, u) :=
      c2_comp (AnalyticAt.pi fun c => (hykA c).2) (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0, u))
    exact c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).analyticAt _)
      (c2_comp (hγA _ hdom) (analyticAt_fst.prod (hyA.prod (hkA.prod analyticAt_snd))))
  have hdγ_u_an : ∀ u ∈ ball (0 : ℂ) T_hit, ∀ a : Index,
      AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (γ_hit p.1 (y_star p.1) (k_star p.1)) p.2 a) (0, u) :=
    fun u hu a => c2_param_deriv_pi_analyticAt jetCalc (x := fun ε τ => γ_hit ε (y_star ε) (k_star ε) τ) (hγ_u_an u hu) a
  have hy₂_an : ∀ t ∈ U, ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => y₂ p.1 p.2 a) (0, t) :=
    fun t ht a => c2_comp (hγ_u_an (s 0 t) (hxsA t ht).2.2.2.2 a) (analyticAt_fst.prod (hxsA t ht).2.1)
  have hv₁_an : ∀ t ∈ U, ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => v₁ p.1 p.2 a) (0, t) :=
    fun t ht a => ((hs'_an t ht).inv (hs'_ne0 t ht)).fun_mul (c2_param_deriv_pi_analyticAt jetCalc (hy₁_an t ht) a)
  have hv₂_an : ∀ t ∈ U, ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => v₂ p.1 p.2 a) (0, t) :=
    fun t ht a => c2_comp (hdγ_u_an (s 0 t) (hxsA t ht).2.2.2.2 a) (analyticAt_fst.prod (hxsA t ht).2.1)
  have hJ_an_at : ∀ y₀ ∈ ball (0 : MPt) r, ∀ c d : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => jacobian (χ p.1) p.2 c d) (0, y₀) := by
    intro y₀ hy₀ c d
    have hcomp : AnalyticAt ℂ (fun p : ℂ × MPt => χ p.1 p.2 c) (0, y₀) :=
      c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _)
        (hχA (0, y₀) ⟨mem_ball_self hη, hy₀⟩)
    refine (c2_param_coordPartial_analyticAt hcomp d).congr ?_
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hη, hy₀⟩] with p hp
    have hχd : DifferentiableAt ℂ (χ p.1) p.2 := (c2_slice_snd (hχA p hp)).differentiableAt
    have hpd : DifferentiableAt ℂ (fun u => χ p.1 u c) p.2 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).differentiableAt).comp p.2 hχd
    rw [coordPartial_eq_fderiv _ p.2 hpd d]
    have hf := congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single d 1))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).hasFDerivAt.comp p.2 hχd.hasFDerivAt).fderiv
    exact hf
  have hg_raw_an_at : ∀ y₀ ∈ ball (0 : MPt) r, χ 0 y₀ ∈ ball (0 : Point) ρ₀ → ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g_raw p.1 p.2 a b) (0, y₀) := by
    intro y₀ hy₀ hχ₀ a b
    have hpb_an : AnalyticAt ℂ (fun p : ℂ × MPt => pullback (χ p.1) (g_off p.1) p.2 a b) (0, y₀) := by
      have hgcomp : ∀ c d : Index, AnalyticAt ℂ (fun p : ℂ × MPt => g_off p.1 (χ p.1 p.2) c d) (0, y₀) :=
        fun c d => c2_comp (hgA c d (0, χ 0 y₀) ⟨mem_ball_self hη, hχ₀⟩)
          (analyticAt_fst.prod (hχA (0, y₀) ⟨mem_ball_self hη, hy₀⟩))
      have hpb_eq : (fun p : ℂ × MPt => pullback (χ p.1) (g_off p.1) p.2 a b) =
          fun p : ℂ × MPt => ∑ d : Index,
            (∑ c : Index, jacobian (χ p.1) p.2 c a * g_off p.1 (χ p.1 p.2) c d) *
              jacobian (χ p.1) p.2 d b :=
        funext fun p => by simp only [pullback, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hpb_eq]
      exact Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (Finset.analyticAt_fun_sum Finset.univ fun c _ =>
          (hJ_an_at y₀ hy₀ c a).fun_mul (hgcomp c d)).fun_mul (hJ_an_at y₀ hy₀ d b)
    refine hpb_an.congr ?_
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hη, hy₀⟩] with p hp
    exact (hpb p.1 hp.1 p.2 hp.2 a b).symm
  have hode1 : ∀ t ∈ U,
      (∀ a : Index, jetTrunc N (fun ε => deriv (fun τ => y₁ ε τ a) t) =
        jetTrunc N (fun ε => s' ε t * v₁ ε t a)) ∧
      (∀ m : Index, jetTrunc N (fun ε => deriv (fun τ => v₁ ε τ m) t +
        s' ε t * christoffelAction (g_off ε) (y₁ ε t) (v₁ ε t) (v₁ ε t) m) = 0) :=
    fun t ht => c2_y1_v1_ode trLin jetCalc compCong hUo hη hgA hgSym hχA hpb hrawDet hauxA hσA hauxCong
      (fun τ hτ => ⟨(hxsA τ hτ).1, (hxsA τ hτ).2.1, (hxsA τ hτ).2.2.1, (hxsA τ hτ).2.2.2.1⟩)
      hcA hc0 hray hJ_an_at hg_raw_an_at ht
  have hy₂_0_eq : ∀ t ∈ U, y₂ 0 t = y₁ 0 t := by
    have hγ0_line : ∀ u ∈ ball (0 : ℂ) T_hit,
        γ_hit 0 (y_star 0) (k_star 0) u = y_star 0 + u • k_star 0 := by
      intro u hu
      have hfl := (hGeo 0 (mem_ball_self hη)).2 (y_star 0) (k_star 0) hy0 hk0
      have hcont0 : ContinuousAt (γ_hit 0 (y_star 0) (k_star 0)) 0 :=
        (AnalyticAt.pi fun c => c2_slice_snd (hγ_u_an 0 (mem_ball_self hT) c)).continuousAt
      have hmem0 : γ_hit 0 (y_star 0) (k_star 0) 0 ∈ ball (0 : Point) ρ₀ := by
        rw [hfl.1, mem_ball_zero_iff]; linarith
      obtain ⟨r', hr', hsub'⟩ := Metric.isOpen_iff.mp
        (isOpen_interior : IsOpen (interior (γ_hit 0 (y_star 0) (k_star 0) ⁻¹' ball (0 : Point) ρ₀))) 0
        (mem_interior_iff_mem_nhds.mpr (hcont0.preimage_mem_nhds (isOpen_ball.mem_nhds hmem0)))
      let r'' : ℝ := min r' T_hit
      have hr'' : 0 < r'' := lt_min hr' hT
      have hdd0 : ∀ w ∈ ball (0 : ℂ) r'', deriv (deriv (γ_hit 0 (y_star 0) (k_star 0))) w = 0 := by
        intro w hw
        have hwT : ‖w‖ < T_hit := (mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _)
        have hwρ : γ_hit 0 (y_star 0) (k_star 0) w ∈ ball (0 : Point) ρ₀ :=
          show w ∈ γ_hit 0 (y_star 0) (k_star 0) ⁻¹' ball (0 : Point) ρ₀ from
            interior_subset (hsub' (ball_subset_ball (min_le_left _ _) hw))
        rw [(hfl.2.2 w hwT).deriv]
        funext m; simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero, christoffelAction]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [c2_flat_connection_zero (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwρ) hg0), zero_mul, zero_mul]
      have hd_const : ∀ w ∈ ball (0 : ℂ) r'', deriv (γ_hit 0 (y_star 0) (k_star 0)) w = k_star 0 := by
        intro w hw
        funext c
        have h1 := c2_jt_eq_const_ball jetCalc hr'' (f := fun τ => deriv (γ_hit 0 (y_star 0) (k_star 0)) τ c)
          (fun τ hτ => (c2_slice_snd (hdγ_u_an τ (ball_subset_ball (min_le_right _ _) hτ) c)).differentiableAt)
          (fun τ hτ => by
            have hd := (c2_hasDerivAt_pi (hfl.2.2 τ ((mem_ball_zero_iff.mp hτ).trans_le (min_le_right _ _))) c).deriv
            have h0 := congrFun (hdd0 τ hτ) c
            have heq := (hfl.2.2 τ ((mem_ball_zero_iff.mp hτ).trans_le (min_le_right _ _))).deriv
            rw [heq] at h0; exact hd.trans h0) w hw
        rw [h1, hfl.2.1]
      have hγ_r'' : ∀ w ∈ ball (0 : ℂ) r'', γ_hit 0 (y_star 0) (k_star 0) w = y_star 0 + w • k_star 0 := by
        intro w hw
        funext c
        have h1 := c2_jt_eq_const_ball jetCalc hr'' (f := fun τ => γ_hit 0 (y_star 0) (k_star 0) τ c - (y_star 0 c + τ * k_star 0 c))
          (fun τ hτ => (c2_slice_snd (hγ_u_an τ (ball_subset_ball (min_le_right _ _) hτ) c)).differentiableAt.sub
            ((differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))))
          (fun τ hτ => by
            have hda := c2_hasDerivAt_pi (AnalyticAt.pi fun a =>
              c2_slice_snd (hγ_u_an τ (ball_subset_ball (min_le_right _ _) hτ) a)).differentiableAt.hasDerivAt c
            have hdb : HasDerivAt (fun z => y_star 0 c + z * k_star 0 c) (k_star 0 c) τ :=
              (((hasDerivAt_id τ).mul_const (k_star 0 c)).const_add (y_star 0 c)).congr_deriv (one_mul _)
            rw [(hda.fun_sub hdb).deriv, congrFun (hd_const τ hτ) c, sub_self]) w hw
        have h0 : γ_hit 0 (y_star 0) (k_star 0) 0 c - (y_star 0 c + 0 * k_star 0 c) = 0 := by
          rw [hfl.1]; ring
        rw [h0] at h1
        simpa using sub_eq_zero.mp h1
      funext c
      have hA1 : AnalyticOnNhd ℂ (fun τ => γ_hit 0 (y_star 0) (k_star 0) τ c) (ball (0 : ℂ) T_hit) :=
        fun τ hτ => c2_slice_snd (hγ_u_an τ hτ c)
      have hA2 : AnalyticOnNhd ℂ (fun τ => y_star 0 c + τ * k_star 0 c) (ball (0 : ℂ) T_hit) :=
        fun τ _ => analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
      have hev : (fun τ => γ_hit 0 (y_star 0) (k_star 0) τ c) =ᶠ[𝓝 (0 : ℂ)] fun τ => y_star 0 c + τ * k_star 0 c :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr'')) fun τ hτ => congrFun (hγ_r'' τ hτ) c
      exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 (convex_ball (0 : ℂ) T_hit).isPreconnected
        (mem_ball_self hT) hev hu
    have hs0_val : s 0 t₀ = 0 := by
      have h := (c2_jt_eq_zero_iff jetCalc N _).1 hs0 0 (Nat.zero_le N)
      simpa [ampTaylorCoeff, iteratedDeriv_zero] using h
    have hy1_t₀ : y₁ 0 t₀ = y_star 0 := funext fun c => by
      have h := (c2_jt_eq_iff jetCalc N _ _).1 (hyInit c) 0 (Nat.zero_le N)
      simpa [ampTaylorCoeff, iteratedDeriv_zero] using h
    have hv1_t₀ : v₁ 0 t₀ = k_star 0 := funext fun c => by
      have hd1 := (c2_jt_eq_iff jetCalc N _ _).1 (hdyInit c) 0 (Nat.zero_le N)
      have hd2 := (c2_jt_eq_iff jetCalc N _ _).1 hdsInit 0 (Nat.zero_le N)
      simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hd1 hd2
      change (s' 0 t₀)⁻¹ * deriv (y₁ 0) t₀ c = k_star 0 c
      have hds0 : s' 0 t₀ = v_scale 0 := hd2
      have hdy0 : deriv (y₁ 0) t₀ c = v_scale 0 * k_star 0 c := hd1
      rw [hds0, hdy0, inv_mul_cancel_left₀ hv0]
    have hv1_const : ∀ t ∈ U, v₁ 0 t = k_star 0 := by
      intro t ht; funext c
      have h0 := cocycle.1 0 hUo hUp ht₀
        (F := fun p : ℂ × ℂ => v₁ 0 p.2 c - k_star 0 c)
        (fun τ hτ => (c2_comp (c2_slice_snd (hv₁_an τ hτ c))
            (analyticAt_snd : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (0, τ))).fun_sub analyticAt_const)
        (by
          rw [c2_jt_eq_zero_iff jetCalc]
          intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
          simp [ampTaylorCoeff, congrFun hv1_t₀ c])
        (fun τ hτ => by
          rw [c2_jt_eq_zero_iff jetCalc]
          intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
          simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
          have hdv0 := (c2_jt_eq_zero_iff jetCalc N _).1 ((hode1 τ hτ).2 c) 0 (Nat.zero_le N)
          simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hdv0
          have hΓ0 : christoffelAction (g_off 0) (y₁ 0 τ) (v₁ 0 τ) (v₁ 0 τ) c = 0 := by
            simp only [christoffelAction]
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            rw [c2_flat_connection_zero (Filter.eventually_of_mem (isOpen_ball.mem_nhds (hxsA τ hτ).2.2.2.1) hg0),
              zero_mul, zero_mul]
          rw [hΓ0, mul_zero, add_zero] at hdv0
          rw [deriv_sub_const, hdv0]) t ht
      have hval := (c2_jt_eq_zero_iff jetCalc 0 _).1 h0 0 le_rfl
      simpa [ampTaylorCoeff, iteratedDeriv_zero, sub_eq_zero] using hval
    intro t ht
    rw [show y₂ 0 t = γ_hit 0 (y_star 0) (k_star 0) (s 0 t) from rfl, hγ0_line (s 0 t) (hxsA t ht).2.2.2.2]
    funext c
    have h0 := cocycle.1 0 hUo hUp ht₀
      (F := fun p : ℂ × ℂ => y₁ 0 p.2 c - (y_star 0 c + s 0 p.2 * k_star 0 c))
      (fun τ hτ => (c2_comp (c2_slice_snd (hy₁_an τ hτ c))
          (analyticAt_snd : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (0, τ))).fun_sub
        (analyticAt_const.fun_add ((c2_comp (c2_slice_snd (hxsA τ hτ).2.1)
          (analyticAt_snd : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (0, τ))).fun_mul analyticAt_const)))
      (by
        rw [c2_jt_eq_zero_iff jetCalc]
        intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
        simp [ampTaylorCoeff, congrFun hy1_t₀ c, hs0_val])
      (fun τ hτ => by
        rw [c2_jt_eq_zero_iff jetCalc]
        intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
        simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
        have hda : HasDerivAt (fun u => y₁ 0 u c) (s' 0 τ * v₁ 0 τ c) τ := by
          have hd := c2_hasDerivAt_pi (AnalyticAt.pi fun a => c2_slice_snd (hy₁_an τ hτ a)).differentiableAt.hasDerivAt c
          refine hd.congr_deriv ?_
          change deriv (y₁ 0) τ c = s' 0 τ * ((s' 0 τ)⁻¹ * deriv (y₁ 0) τ c)
          rw [mul_inv_cancel_left₀ (hs'_ne0 τ hτ)]
        have hdb : HasDerivAt (fun u => y_star 0 c + s 0 u * k_star 0 c) (s' 0 τ * k_star 0 c) τ :=
          ((c2_slice_snd (hxsA τ hτ).2.1).differentiableAt.hasDerivAt.mul_const (k_star 0 c)).const_add (y_star 0 c)
        rw [(hda.fun_sub hdb).deriv, congrFun (hv1_const τ hτ) c, sub_self]) t ht
    have hval := (c2_jt_eq_zero_iff jetCalc 0 _).1 h0 0 le_rfl
    simp only [ampTaylorCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] at hval
    exact (sub_eq_zero.mp hval).symm
  have hode2 : ∀ t ∈ U,
      (∀ a : Index, jetTrunc N (fun ε => deriv (fun τ => y₂ ε τ a) t) =
        jetTrunc N (fun ε => s' ε t * v₂ ε t a)) ∧
      (∀ m : Index, jetTrunc N (fun ε => deriv (fun τ => v₂ ε τ m) t +
        s' ε t * christoffelAction (g_off ε) (y₂ ε t) (v₂ ε t) (v₂ ε t) m) = 0) := by
    intro t ht
    have hev_dom : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ ball (0 : ℂ) η ∧ ‖y_star ε‖ < R_hit ∧ ‖k_star ε‖ < 5 ∧
        ‖s ε t‖ < T_hit ∧ AnalyticAt ℂ (s ε) t := by
      have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ ball (0 : ℂ) η := isOpen_ball.mem_nhds (mem_ball_self hη)
      have h2 := (AnalyticAt.pi fun c => (hykA c).1).continuousAt.norm.eventually (Iio_mem_nhds hy0)
      have h3 := (AnalyticAt.pi fun c => (hykA c).2).continuousAt.norm.eventually (Iio_mem_nhds hk0)
      have h4 := (c2_slice_eps (hxsA t ht).2.1).continuousAt.norm.eventually
        (Iio_mem_nhds (mem_ball_zero_iff.mp (hxsA t ht).2.2.2.2))
      have h5 := ((continuousAt_id.prodMk continuousAt_const).eventually (hxsA t ht).2.1.eventually_analyticAt).mono
        fun ε hε => c2_slice_snd hε
      filter_upwards [h1, h2, h3, h4, h5] with ε h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun a => c2_jt_congr jetCalc N ?_, fun m => ?_⟩
    · filter_upwards [hev_dom] with ε ⟨hε, hyε, hkε, hsε, hsAε⟩
      have hγ_d : DifferentiableAt ℂ (γ_hit ε (y_star ε) (k_star ε)) (s ε t) :=
        (c2_comp (hγA (ε, y_star ε, k_star ε, s ε t) ⟨hε, hyε, hkε, hsε⟩)
          (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))).differentiableAt
      have hcomp := (c2_hasDerivAt_pi (hγ_d.hasDerivAt.scomp t hsAε.differentiableAt.hasDerivAt) a).deriv
      simpa [y₂, s', v₂] using hcomp
    · have hev0 : (fun ε => deriv (fun τ => v₂ ε τ m) t +
          s' ε t * christoffelAction (g_off ε) (y₂ ε t) (v₂ ε t) (v₂ ε t) m) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
        filter_upwards [hev_dom] with ε ⟨hε, hyε, hkε, hsε, hsAε⟩
        have hgeo_d := ((hGeo ε hε).2 (y_star ε) (k_star ε) hyε hkε).2.2 (s ε t) hsε
        have hcomp := (c2_hasDerivAt_pi (hgeo_d.scomp t hsAε.differentiableAt.hasDerivAt) m).deriv
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg] at hcomp
        change deriv (fun s_1 => (deriv (γ_hit ε (y_star ε) (k_star ε)) ∘ s ε) s_1 m) t +
          s' ε t * christoffelAction (g_off ε) (y₂ ε t) (v₂ ε t) (v₂ ε t) m = 0
        rw [hcomp]; ring
      rw [c2_jt_congr jetCalc N hev0, c2_jt_zero jetCalc N]
  have hinit : ∀ a : Index,
      jetTrunc N (fun ε => y₁ ε t₀ a) = jetTrunc N (fun ε => y₂ ε t₀ a) ∧
      jetTrunc N (fun ε => v₁ ε t₀ a) = jetTrunc N (fun ε => v₂ ε t₀ a) := by
    have hs0_eq : jetTruncVec N (fun ε (_ : Fin 1) => s ε t₀) = jetTruncVec N (fun _ (_ : Fin 1) => (0 : ℂ)) :=
      funext fun _ => hs0.trans (c2_jt_zero jetCalc N).symm
    have hev_dom0 : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ ball (0 : ℂ) η ∧ ‖y_star ε‖ < R_hit ∧ ‖k_star ε‖ < 5 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη),
        (AnalyticAt.pi fun c => (hykA c).1).continuousAt.norm.eventually (Iio_mem_nhds hy0),
        (AnalyticAt.pi fun c => (hykA c).2).continuousAt.norm.eventually (Iio_mem_nhds hk0)] with ε h1 h2 h3 using ⟨h1, h2, h3⟩
    have hproj1 : AnalyticAt ℂ (fun p : ℂ × (Fin 1 → ℂ) => (p.1, p.2 0)) (0, fun _ => s 0 t₀) :=
      analyticAt_fst.prod (c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _) analyticAt_snd)
    intro a
    refine ⟨?_, ?_⟩
    · have hcomp := compCong (Fin 1) N
        (fun p => γ_hit p.1 (y_star p.1) (k_star p.1) (p.2 0) a)
        (fun p => γ_hit p.1 (y_star p.1) (k_star p.1) (p.2 0) a)
        (fun ε _ => s ε t₀) (fun _ _ => 0)
        (AnalyticAt.pi fun _ => c2_slice_eps (hxsA t₀ ht₀).2.1) analyticAt_const
        (c2_comp (hγ_u_an (s 0 t₀) (hxsA t₀ ht₀).2.2.2.2 a) hproj1)
        (c2_comp (hγ_u_an (s 0 t₀) (hxsA t₀ ht₀).2.2.2.2 a) hproj1)
        (Filter.Eventually.of_forall fun _ => rfl) hs0_eq
      have h0_ev : (fun ε => γ_hit ε (y_star ε) (k_star ε) 0 a) =ᶠ[𝓝 (0 : ℂ)] fun ε => y_star ε a :=
        hev_dom0.mono fun ε ⟨hε, hyε, hkε⟩ => congrFun ((hGeo ε hε).2 (y_star ε) (k_star ε) hyε hkε).1 a
      exact (hyInit a).trans ((c2_jt_congr jetCalc N h0_ev).symm.trans hcomp.symm)
    · have hcomp := compCong (Fin 1) N
        (fun p => deriv (γ_hit p.1 (y_star p.1) (k_star p.1)) (p.2 0) a)
        (fun p => deriv (γ_hit p.1 (y_star p.1) (k_star p.1)) (p.2 0) a)
        (fun ε _ => s ε t₀) (fun _ _ => 0)
        (AnalyticAt.pi fun _ => c2_slice_eps (hxsA t₀ ht₀).2.1) analyticAt_const
        (c2_comp (hdγ_u_an (s 0 t₀) (hxsA t₀ ht₀).2.2.2.2 a) hproj1)
        (c2_comp (hdγ_u_an (s 0 t₀) (hxsA t₀ ht₀).2.2.2.2 a) hproj1)
        (Filter.Eventually.of_forall fun _ => rfl) hs0_eq
      have h0_ev : (fun ε => deriv (γ_hit ε (y_star ε) (k_star ε)) 0 a) =ᶠ[𝓝 (0 : ℂ)] fun ε => k_star ε a :=
        hev_dom0.mono fun ε ⟨hε, hyε, hkε⟩ => congrFun ((hGeo ε hε).2 (y_star ε) (k_star ε) hyε hkε).2.1 a
      have hv1_eq : jetTrunc N (fun ε => v₁ ε t₀ a) = jetTrunc N (fun ε => k_star ε a) := by
        have hdy1A : AnalyticAt ℂ (fun ε => deriv (y₁ ε) t₀ a) 0 :=
          c2_slice_eps (c2_param_deriv_pi_analyticAt jetCalc (hy₁_an t₀ ht₀) a)
        have hsinvA : AnalyticAt ℂ (fun ε => (s' ε t₀)⁻¹) 0 :=
          (c2_slice_eps (hs'_an t₀ ht₀)).inv (hs'_ne0 t₀ ht₀)
        change jetTrunc N (fun ε => (s' ε t₀)⁻¹ * deriv (y₁ ε) t₀ a) = _
        rw [c2_jt_mul jetCalc N hsinvA hdy1A,
          c2_jt_inv_congr jetCalc N (c2_slice_eps (hs'_an t₀ ht₀)) hvA (hs'_ne0 t₀ ht₀) hdsInit,
          hdyInit a, c2_jt_mul jetCalc N hvA (hykA a).2, ← mul_assoc,
          (c2_jt_inv_mul jetCalc N hvA hv0).1, one_mul]
      exact hv1_eq.trans ((c2_jt_congr jetCalc N h0_ev).symm.trans hcomp.symm)
  have huniq := c2_geodesic_ode_unique_mod cocycle jetCalc hUo hUp ht₀ hη hgA hg0
    (fun t ht => ⟨fun a => ⟨hy₁_an t ht a, hy₂_an t ht a, hv₁_an t ht a, hv₂_an t ht a⟩,
      hs'_an t ht, (hxsA t ht).2.2.2.1, by rw [hy₂_0_eq t ht]; exact (hxsA t ht).2.2.2.1⟩)
    (fun t ht a => ⟨(hode1 t ht).1 a, (hode2 t ht).1 a⟩)
    (fun t ht m => ⟨(hode1 t ht).2 m, (hode2 t ht).2 m⟩) hinit
  intro t ht a
  refine ⟨(huniq t ht a).1, ?_⟩
  have hdy1_ev : (fun ε => deriv (fun τ => χ ε (x ε τ)) t a) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => s' ε t * v₁ ε t a := by
    filter_upwards [(c2_slice_eps (hs'_an t ht)).continuousAt.eventually_ne (hs'_ne0 t ht)] with ε hsε
    change deriv (y₁ ε) t a = s' ε t * ((s' ε t)⁻¹ * deriv (y₁ ε) t a)
    rw [mul_inv_cancel_left₀ hsε]
  rw [c2_jt_congr jetCalc N hdy1_ev,
    c2_jt_mul jetCalc N (c2_slice_eps (hs'_an t ht)) (c2_slice_eps (hv₁_an t ht a)),
    (huniq t ht a).2,
    ← c2_jt_mul jetCalc N (c2_slice_eps (hs'_an t ht)) (c2_slice_eps (hv₂_an t ht a))]

/-! ### Part 4: Clause (3) — Tractor parallel transport intertwining -/

private theorem c2_trFormMatAt_det_ne_zero {M : Matrix Index Index ℂ} (hM : M.det ≠ 0) :
    (trFormMatAt M).det ≠ 0 := by
  have h05 : ∀ (N : Matrix Index Index ℂ) (q : Fin 6),
      trFormMatAt N 0 q = if q = 5 then 1 else 0 := fun N q => by
    fin_cases q <;> simp [trFormMatAt, trFormAt, metricPair, dotProduct, Matrix.mulVec, trMu, trIdx,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have h50 : ∀ (N : Matrix Index Index ℂ) (q : Fin 6),
      trFormMatAt N 5 q = if q = 0 then 1 else 0 := fun N q => by
    fin_cases q <;> simp [trFormMatAt, trFormAt, metricPair, dotProduct, Matrix.mulVec, trMu, trIdx,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hmid : ∀ (N : Matrix Index Index ℂ) (l q : Fin 6), l ≠ 0 → l ≠ 5 →
      trFormMatAt N l q = if q = 0 ∨ q = 5 then 0 else N (trUnIdx l) (trUnIdx q) := by
    intro N l q hl0 hl5
    have hmu : ∀ r : Fin 6, r ≠ 0 → r ≠ 5 → trMu (Pi.single r (1 : ℂ)) = Pi.single (trUnIdx r) 1 := by
      intro r hr0 hr5; funext p; rcases p with ⟨a, b⟩
      fin_cases r <;> try contradiction
      all_goals (fin_cases a <;> fin_cases b <;> rfl)
    have hmu0 : trMu (Pi.single (0 : Fin 6) (1 : ℂ)) = 0 := by
      funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
    have hmu5 : trMu (Pi.single (5 : Fin 6) (1 : ℂ)) = 0 := by
      funext p; rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
    by_cases hq0 : q = 0
    · subst hq0; simp [trFormMatAt, trFormAt, hl0, hl5, hmu0, metricPair]
    · by_cases hq5 : q = 5
      · subst hq5; simp [trFormMatAt, trFormAt, hl0, hl5, hmu5, metricPair]
      · simp only [trFormMatAt, Matrix.of_apply, trFormAt, Pi.single_apply, hl0.symm, hl5.symm,
          hq0, hq5, Ne.symm hq0, Ne.symm hq5, or_self, ↓reduceIte, hmu l hl0 hl5, hmu q hq0 hq5]
        simp [metricPair, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hmul : trFormMatAt M⁻¹ * trFormMatAt M = 1 := by
    have hinv := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)
    ext l k
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hl0 : l = 0
    · subst hl0
      simp_rw [h05]
      simp [Finset.sum_ite_eq', h50, eq_comm]
    · by_cases hl5 : l = 5
      · subst hl5
        simp_rw [h50]
        simp [Finset.sum_ite_eq', h05, eq_comm]
      · simp_rw [hmid M⁻¹ l _ hl0 hl5]
        by_cases hk0 : k = 0
        · subst hk0
          refine (Finset.sum_eq_zero fun r _ => ?_).trans (by simp [hl0])
          by_cases hr : r = 0 ∨ r = 5
          · simp [hr]
          · push Not at hr
            simp only [hr.1, hr.2, or_self, ↓reduceIte, hmid M r 0 hr.1 hr.2]; simp
        · by_cases hk5 : k = 5
          · subst hk5
            refine (Finset.sum_eq_zero fun r _ => ?_).trans (by simp [hl5])
            by_cases hr : r = 0 ∨ r = 5
            · simp [hr]
            · push Not at hr
              simp only [hr.1, hr.2, or_self, ↓reduceIte, hmid M r 5 hr.1 hr.2]; simp
          · have hsum_mid : ∑ r : Fin 6,
                (if r = 0 ∨ r = 5 then 0 else M⁻¹ (trUnIdx l) (trUnIdx r)) * trFormMatAt M r k =
                (M⁻¹ * M) (trUnIdx l) (trUnIdx k) := by
              rw [Fin.sum_univ_six, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
                Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [true_or, or_true, ↓reduceIte, zero_mul, zero_add, add_zero,
                show ¬((1 : Fin 6) = 0 ∨ (1 : Fin 6) = 5) by decide,
                show ¬((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 5) by decide,
                show ¬((3 : Fin 6) = 0 ∨ (3 : Fin 6) = 5) by decide,
                show ¬((4 : Fin 6) = 0 ∨ (4 : Fin 6) = 5) by decide]
              rw [hmid M 1 k (by decide) (by decide), hmid M 2 k (by decide) (by decide),
                hmid M 3 k (by decide) (by decide), hmid M 4 k (by decide) (by decide)]
              simp only [hk0, hk5, or_self, ↓reduceIte]
              have h1 : trUnIdx 1 = (0, 0) := rfl
              have h2 : trUnIdx 2 = (0, 1) := rfl
              have h3 : trUnIdx 3 = (1, 0) := rfl
              have h4 : trUnIdx 4 = (1, 1) := rfl
              rw [h1, h2, h3, h4]; ring
            rw [hsum_mid, hinv, Matrix.one_apply]
            have hiff : trUnIdx l = trUnIdx k ↔ l = k := by
              fin_cases l <;> try contradiction
              all_goals (fin_cases k <;> try contradiction)
              all_goals decide
            simp [hiff]
  intro h0
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
  exact zero_ne_one h1

private theorem c2_param_trConn_analyticAt {Λ : ℂ} {g_off : ℂ → MetricField} {y₀ v₀ : Point}
    (hg : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × Point => g_off p.1 p.2 a b) (0, y₀))
    (hdet : (g_off 0 y₀).det ≠ 0) (u : Fin 6 → ℂ) (l : Fin 6) :
    AnalyticAt ℂ (fun p : ℂ × (Index ⊕ Index → ℂ) =>
      trConn (p.1 * Λ) (g_off p.1) (fun a => p.2 (.inl a)) (fun a => p.2 (.inr a)) u l)
      (0, Sum.elim y₀ v₀) := by
  let toY : (Index ⊕ Index → ℂ) → Point := fun w a => w (.inl a)
  let toV : (Index ⊕ Index → ℂ) → Point := fun w a => w (.inr a)
  have hY : AnalyticAt ℂ (fun p : ℂ × (Index ⊕ Index → ℂ) => (p.1, toY p.2)) (0, Sum.elim y₀ v₀) :=
    analyticAt_fst.prod (AnalyticAt.pi fun a =>
      c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index ⊕ Index => ℂ) (.inl a)).analyticAt _) analyticAt_snd)
  have hV : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × (Index ⊕ Index → ℂ) => toV p.2 a) (0, Sum.elim y₀ v₀) := fun a =>
    c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index ⊕ Index => ℂ) (.inr a)).analyticAt _) analyticAt_snd
  have hg_comp : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × (Index ⊕ Index → ℂ) => g_off p.1 (toY p.2) a b)
      (0, Sum.elim y₀ v₀) := fun a b => c2_comp (hg a b) hY
  have hmp : AnalyticAt ℂ (fun p : ℂ × (Index ⊕ Index → ℂ) => metricPair (g_off p.1 (toY p.2)) (toV p.2) (trMu u))
      (0, Sum.elim y₀ v₀) := by
    show AnalyticAt ℂ (fun p : ℂ × (Index ⊕ Index → ℂ) =>
      ∑ a : Index, toV p.2 a * ∑ b : Index, g_off p.1 (toY p.2) a b * trMu u b) (0, Sum.elim y₀ v₀)
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (hV a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hg_comp a b).fun_mul analyticAt_const)
  have hch : ∀ m : Index, AnalyticAt ℂ (fun p : ℂ × (Index ⊕ Index → ℂ) =>
      christoffelAction (g_off p.1) (toY p.2) (toV p.2) (trMu u) m) (0, Sum.elim y₀ v₀) := fun m =>
    Finset.analyticAt_fun_sum Finset.univ fun a _ => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      ((c2_comp (c2_param_connection_analyticAt hg hdet a b m) hY).fun_mul (hV a)).fun_mul analyticAt_const
  fin_cases l
  · exact hmp.neg
  · exact (hch (0, 0)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add analyticAt_const).fun_mul
        (hV (0, 0)))
  · exact (hch (0, 1)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add analyticAt_const).fun_mul
        (hV (0, 1)))
  · exact (hch (1, 0)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add analyticAt_const).fun_mul
        (hV (1, 0)))
  · exact (hch (1, 1)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add analyticAt_const).fun_mul
        (hV (1, 1)))
  · exact (((analyticAt_fst.fun_mul analyticAt_const).div_const).neg).fun_mul hmp

private theorem c2_tractor_hdM_ev
    (trLin : T_4_2_tractor_linear)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    {Λ : ℂ} {η r ρ₀ R_hit T_hit : ℝ}
    {g_raw g_off : ℂ → MetricField} {χ : ℂ → MPt → MPt}
    {γ_hit : ℂ → Point → Point → ℂ → Point}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {x : ℂ → ℂ → MPt} {s : ℂ → ℂ → ℂ} {y_star k_star : ℂ → MPt}
    {U_tr : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {t : ℂ}
    (hη : 0 < η)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀))
    (hgSym : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : Point) ρ₀, ∀ a b : Index, g_off ε y a b = g_off ε y b a)
    (hFlow : ∀ ε ∈ ball (0 : ℂ) η, IsGeodesicFlowOn (g_off ε) R_hit 5 T_hit (γ_hit ε) ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε) ∧
      ∀ (p k : Point) (u : ℂ), ‖p‖ < R_hit → ‖k‖ < 5 → ‖u‖ < T_hit → ‖γ_hit ε p k u‖ < ρ₀)
    (hχA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => χ v.1 v.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) r))
    (hpb : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      g_raw ε y a b = pullback (χ ε) (g_off ε) y a b)
    (hrawDet : ∀ y ∈ ball (0 : MPt) r, (g_raw 0 y).det ≠ 0)
    (hxt : (∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      (∀ a b : Fin 6, AnalyticAt ℂ (fun v : ℂ × ℂ => U_tr v.1 v.2 a b) (0, t)) ∧
      x 0 t ∈ ball (0 : MPt) r ∧ χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀ ∧ s 0 t ∈ ball (0 : ℂ) T_hit ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun τ => (U_tr p.1 τ).mulVec u)
          (-trConn (p.1 * Λ) (g_raw p.1) (x p.1 p.2) (deriv (x p.1) p.2) ((U_tr p.1 p.2).mulVec u)) p.2)
    (hykA : ∀ a : Index, AnalyticAt ℂ (fun ε => y_star ε a) 0 ∧ AnalyticAt ℂ (fun ε => k_star ε a) 0)
    (hy0 : ‖y_star 0‖ < R_hit) (hk0 : ‖k_star 0‖ < 5)
    (hB_an : ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => A_tr p.1 (y_star p.1) (k_star p.1) (s p.1 p.2) l m) (0, t))
    (hB_det : (A_tr 0 (y_star 0) (k_star 0) (s 0 t)).det ≠ 0)
    (hBinv_an : ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => (A_tr p.1 (y_star p.1) (k_star p.1) (s p.1 p.2))⁻¹ l m) (0, t))
    (hJ_an : ∀ c d : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => p59FderivMatrix (χ p.1) (x p.1 p.2) c d) (0, t))
    (hy1_an : ∀ c : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => χ p.1 (x p.1 p.2) c) (0, t))
    (a b : Fin 6) :
    let F : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε τ => trFrameMat (p59FderivMatrix (χ ε) (x ε τ))
    let W : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε τ => F ε τ * U_tr ε τ
    let B : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε τ => A_tr ε (y_star ε) (k_star ε) (s ε τ)
    let C_off : ℂ → Point → Point → Matrix (Fin 6) (Fin 6) ℂ := fun ε y v =>
      Matrix.of fun l k => trConn (ε * Λ) (g_off ε) y v (Pi.single k 1) l
    (fun ε => deriv (fun τ => ((B ε τ)⁻¹ * W ε τ) a b) t) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ((B ε t)⁻¹ *
        (C_off ε (γ_hit ε (y_star ε) (k_star ε) (s ε t))
            (deriv (s ε) t • deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t)) -
          C_off ε (χ ε (x ε t)) (deriv (fun τ => χ ε (x ε τ)) t)) *
        W ε t) a b := by
  intro F W B C_off
  have hev_dom : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ ball (0 : ℂ) η ∧ ‖y_star ε‖ < R_hit ∧ ‖k_star ε‖ < 5 ∧
      ‖s ε t‖ < T_hit ∧ AnalyticAt ℂ (s ε) t ∧ x ε t ∈ ball (0 : MPt) r ∧
      χ ε (x ε t) ∈ ball (0 : Point) ρ₀ ∧ AnalyticAt ℂ (x ε) t ∧
      (g_raw ε (x ε t)).det ≠ 0 ∧ (B ε t).det ≠ 0 ∧
      (∀ l m : Fin 6, AnalyticAt ℂ (fun τ => (B ε τ)⁻¹ l m) t ∧ AnalyticAt ℂ (fun τ => B ε τ l m) t) ∧
      (∀ u : Fin 6 → ℂ, HasDerivAt (fun τ => (U_tr ε τ).mulVec u)
        (-trConn (ε * Λ) (g_raw ε) (x ε t) (deriv (x ε) t) ((U_tr ε t).mulVec u)) t) := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ ball (0 : ℂ) η := isOpen_ball.mem_nhds (mem_ball_self hη)
    have h2 := (AnalyticAt.pi fun c => (hykA c).1).continuousAt.norm.eventually (Iio_mem_nhds hy0)
    have h3 := (AnalyticAt.pi fun c => (hykA c).2).continuousAt.norm.eventually (Iio_mem_nhds hk0)
    have h4 := (c2_slice_eps hxt.2.1).continuousAt.norm.eventually
      (Iio_mem_nhds (mem_ball_zero_iff.mp hxt.2.2.2.2.2.1))
    have h5 := ((continuousAt_id.prodMk continuousAt_const).eventually hxt.2.1.eventually_analyticAt).mono
      fun ε hε => c2_slice_snd hε
    have h6 := (AnalyticAt.pi fun c => c2_slice_eps (hxt.1 c)).continuousAt.eventually
      (isOpen_ball.mem_nhds hxt.2.2.2.1)
    have h7 := (AnalyticAt.pi fun c => c2_slice_eps (hy1_an c)).continuousAt.eventually
      (isOpen_ball.mem_nhds hxt.2.2.2.2.1)
    have h8 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (x ε) t := by
      have hall : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun τ => x ε τ c) t := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk continuousAt_const).eventually (hxt.1 c).eventually_analyticAt).mono
          fun ε hε => c2_slice_snd hε
      exact hall.mono fun ε hε => AnalyticAt.pi hε
    have h9 : ∀ᶠ ε in 𝓝 (0 : ℂ), (g_raw ε (x ε t)).det ≠ 0 := by
      have hg_e : ∀ p q : Index, AnalyticAt ℂ (fun ε => g_raw ε (x ε t) p q) 0 := by
        intro p q
        have hpb_e : AnalyticAt ℂ (fun ε => pullback (χ ε) (g_off ε) (x ε t) p q) 0 := by
          have hpb_eq : (fun ε => pullback (χ ε) (g_off ε) (x ε t) p q) =
              fun ε => ∑ d : Index,
                (∑ c : Index, jacobian (χ ε) (x ε t) c p * g_off ε (χ ε (x ε t)) c d) *
                  jacobian (χ ε) (x ε t) d q :=
            funext fun ε => by simp only [pullback, Matrix.mul_apply, Matrix.transpose_apply]
          rw [hpb_eq]
          refine Finset.analyticAt_fun_sum Finset.univ fun d _ =>
            (Finset.analyticAt_fun_sum Finset.univ fun c _ => ?_).fun_mul ?_
          · have hJc : AnalyticAt ℂ (fun ε => jacobian (χ ε) (x ε t) c p) 0 :=
              (c2_slice_eps (hJ_an c p)).congr (Filter.Eventually.of_forall fun ε =>
                (congrArg (fun M : Matrix Index Index ℂ => M c p) (c2_p59FderivMatrix_eq_jacobian (χ ε) (x ε t))).symm)
            have hgc : AnalyticAt ℂ (fun ε => g_off ε (χ ε (x ε t)) c d) 0 :=
              c2_comp (hgA c d (0, χ 0 (x 0 t)) ⟨mem_ball_self hη, hxt.2.2.2.2.1⟩)
                (analyticAt_id.prod (AnalyticAt.pi fun e => c2_slice_eps (hy1_an e)))
            exact hJc.fun_mul hgc
          · exact (c2_slice_eps (hJ_an d q)).congr (Filter.Eventually.of_forall fun ε =>
              (congrArg (fun M : Matrix Index Index ℂ => M d q) (c2_p59FderivMatrix_eq_jacobian (χ ε) (x ε t))).symm)
        refine hpb_e.congr ?_
        filter_upwards [h1, h6] with ε h1ε h6ε using (hpb ε h1ε (x ε t) h6ε p q).symm
      exact (AnalyticMatrixInverse.analyticAt_det (fun ε => g_raw ε (x ε t)) hg_e).continuousAt.eventually_ne
        (hrawDet (x 0 t) hxt.2.2.2.1)
    have h10 := (AnalyticMatrixInverse.analyticAt_det (fun ε => B ε t) (fun l m => c2_slice_eps (hB_an l m))).continuousAt.eventually_ne
      hB_det
    have h11 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ l m : Fin 6,
        AnalyticAt ℂ (fun τ => (B ε τ)⁻¹ l m) t ∧ AnalyticAt ℂ (fun τ => B ε τ l m) t := by
      rw [Filter.eventually_all]; intro l; rw [Filter.eventually_all]; intro m
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (hBinv_an l m).eventually_analyticAt,
        (continuousAt_id.prodMk continuousAt_const).eventually (hB_an l m).eventually_analyticAt] with ε h1ε h2ε
      exact ⟨c2_slice_snd h1ε, c2_slice_snd h2ε⟩
    have h12 := (continuousAt_id.prodMk continuousAt_const).eventually hxt.2.2.2.2.2.2
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] with
      ε h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 using ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  filter_upwards [hev_dom] with ε ⟨hε, hyε, hkε, hsε, hsAε, hxr, hχρ, hxε, hdetRaw, hdetB, hBA, hUtr⟩
  let Cγ := C_off ε (γ_hit ε (y_star ε) (k_star ε) (s ε t))
    (deriv (s ε) t • deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t))
  let Cx := C_off ε (χ ε (x ε t)) (deriv (fun τ => χ ε (x ε τ)) t)
  have hdB : ∀ l m : Fin 6, HasDerivAt (fun τ => B ε τ l m) (-(Cγ * B ε t) l m) t := by
    intro l m
    have htr := ((hFlow ε hε).2.1.2 (y_star ε) (k_star ε) hyε hkε).2 (s ε t) hsε (Pi.single m 1)
    have hcomp := c2_hasDerivAt_pi (htr.scomp t hsAε.differentiableAt.hasDerivAt) l
    have hfun : (fun s_1 => ((fun s => (A_tr ε (y_star ε) (k_star ε) s).mulVec (Pi.single m 1)) ∘ s ε) s_1 l) =
        fun τ => B ε τ l m := funext fun τ => by
      simp [B]
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    have hcol : (B ε t).mulVec (Pi.single m 1) = fun k => B ε t k m := funext fun k => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg]
    rw [trLin.2.2.2.2.1, hcol]
    simp only [Cγ, C_off, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsc := congrFun ((trLin.2.2.2.1 (ε * Λ) (g_off ε) (γ_hit ε (y_star ε) (k_star ε) (s ε t))
      (deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t)) 0 (Pi.single k 1) 0 (deriv (s ε) t)).2.2.2) l
    simp only [Pi.smul_apply, smul_eq_mul] at hsc
    rw [hsc]; ring
  have hdBinv : ∀ l r : Fin 6, HasDerivAt (fun τ => (B ε τ)⁻¹ l r) (((B ε t)⁻¹ * Cγ) l r) t := by
    intro l r
    have hdiff_inv : ∀ p q : Fin 6, HasDerivAt (fun τ => (B ε τ)⁻¹ p q) (deriv (fun τ => (B ε τ)⁻¹ p q) t) t :=
      fun p q => (hBA p q).1.differentiableAt.hasDerivAt
    have hprod_d : ∀ c : Fin 6,
        ∑ q : Fin 6, deriv (fun τ => (B ε τ)⁻¹ l q) t * B ε t q c +
          ∑ q : Fin 6, (B ε t)⁻¹ l q * (-(Cγ * B ε t) q c) = 0 := by
      intro c
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => (hdiff_inv l q).mul (hdB q c)
      have h1 : (fun _ : ℂ => (1 : Matrix (Fin 6) (Fin 6) ℂ) l c) =ᶠ[𝓝 t]
          fun τ => ∑ q : Fin 6, ((fun τ => (B ε τ)⁻¹ l q) * fun τ => B ε τ q c) τ := by
        have hdet_τ : ∀ᶠ τ in 𝓝 t, (B ε τ).det ≠ 0 :=
          (AnalyticMatrixInverse.analyticAt_det (fun τ => B ε τ) fun p q => (hBA p q).2).continuousAt.eventually_ne hdetB
        exact hdet_τ.mono fun τ hτ => (congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M l c)
          (Matrix.nonsing_inv_mul (B ε τ) (isUnit_iff_ne_zero.2 hτ))).symm
      have h0 := (hsum.congr_of_eventuallyEq h1).deriv
      rw [deriv_const] at h0
      rw [← Finset.sum_add_distrib]
      exact h0.symm
    have hval : deriv (fun τ => (B ε τ)⁻¹ l r) t = ((B ε t)⁻¹ * Cγ) l r := by
      let D : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun p q => deriv (fun τ => (B ε τ)⁻¹ p q) t
      have hrow : ∀ c : Fin 6, (D * B ε t) l c = ((B ε t)⁻¹ * Cγ * B ε t) l c := by
        intro c
        have h := hprod_d c
        simp only [D, Matrix.mul_apply, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib] at h ⊢
        have h1 := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
        rw [h1]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => by ring
      calc deriv (fun τ => (B ε τ)⁻¹ l r) t
          = ∑ q : Fin 6, D l q * (1 : Matrix (Fin 6) (Fin 6) ℂ) q r := by simp [D, Matrix.one_apply]
        _ = ∑ c : Fin 6, (D * B ε t) l c * (B ε t)⁻¹ c r := by
            have h2 : (1 : Matrix (Fin 6) (Fin 6) ℂ) = B ε t * (B ε t)⁻¹ :=
              (Matrix.mul_nonsing_inv (B ε t) (isUnit_iff_ne_zero.2 hdetB)).symm
            conv_lhs => rw [h2]
            simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ c : Fin 6, ((B ε t)⁻¹ * Cγ * B ε t) l c * (B ε t)⁻¹ c r :=
            Finset.sum_congr rfl fun c _ => by rw [hrow c]
        _ = ((B ε t)⁻¹ * Cγ * (B ε t * (B ε t)⁻¹)) l r := by
            simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun x _ => by ring
        _ = ((B ε t)⁻¹ * Cγ) l r := by
            rw [Matrix.mul_nonsing_inv (B ε t) (isUnit_iff_ne_zero.2 hdetB), Matrix.mul_one]
    exact (hdiff_inv l r).congr_deriv hval
  have hdW : ∀ r : Fin 6, HasDerivAt (fun τ => W ε τ r b) (-(Cx * W ε t) r b) t := by
    have hpf := c2_isometry_pushforward trLin jetCalc (ε * Λ) (g_off ε) (g_raw ε) (χ ε) (x ε) t
      (c2_slice_snd (hχA (ε, x ε t) ⟨hε, hxr⟩))
      (fun p q => c2_slice_snd (hgA p q (ε, χ ε (x ε t)) ⟨hε, hχρ⟩))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hχρ) (hgSym ε hε))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hxr) (hpb ε hε)) hdetRaw hxε
    have hcol := hpf.2.2.2.2 (fun τ => (U_tr ε τ).mulVec (Pi.single b 1))
      (-trConn (ε * Λ) (g_raw ε) (x ε t) (deriv (x ε) t) ((U_tr ε t).mulVec (Pi.single b 1)))
      (hUtr (Pi.single b 1))
    rw [neg_add_cancel, Matrix.mulVec_zero, zero_sub] at hcol
    intro r
    have hd_r := c2_hasDerivAt_pi hcol r
    have hfun : (fun τ => (trFrameMat (p59FderivMatrix (χ ε) (x ε τ))).mulVec ((U_tr ε τ).mulVec (Pi.single b 1)) r) =
        fun τ => W ε τ r b := funext fun τ => by
      rw [Matrix.mulVec_mulVec]; simp [W, F, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hfun] at hd_r
    refine hd_r.congr_deriv ?_
    have hcolW : (trFrameMat (p59FderivMatrix (χ ε) (x ε t))).mulVec ((U_tr ε t).mulVec (Pi.single b 1)) =
        fun k => W ε t k b := funext fun k => by
      rw [Matrix.mulVec_mulVec]; simp [W, F, Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [Pi.neg_apply, hcolW]
    rw [trLin.2.2.2.2.1]
    simp [Cx, C_off, Matrix.mul_apply, Matrix.of_apply]
  have hdM : HasDerivAt (fun τ => ((B ε τ)⁻¹ * W ε τ) a b)
      (∑ r : Fin 6, (((B ε t)⁻¹ * Cγ) a r * W ε t r b + (B ε t)⁻¹ a r * (-(Cx * W ε t) r b))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (hdBinv a r).mul (hdW r)
  rw [hdM.deriv]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.mul_sum, Finset.sum_mul, mul_sub, sub_mul,
    mul_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ (congrArg Neg.neg ?_)
  · rw [Finset.sum_comm]
  · exact Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring)

private theorem c2_tractor_hdM_zero
    (trLin : T_4_2_tractor_linear)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    {N : ℕ} {Λ : ℂ} {η r ρ₀ R_hit T_hit : ℝ}
    {g_raw g_off : ℂ → MetricField} {χ : ℂ → MPt → MPt}
    {γ_hit : ℂ → Point → Point → ℂ → Point}
    {A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {x : ℂ → ℂ → MPt} {s : ℂ → ℂ → ℂ} {y_star k_star : ℂ → MPt}
    {U_tr : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {t : ℂ}
    (hη : 0 < η)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀))
    (hgDet : ∀ y ∈ ball (0 : Point) ρ₀, (g_off 0 y).det ≠ 0)
    (hgSym : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : Point) ρ₀, ∀ a b : Index, g_off ε y a b = g_off ε y b a)
    (hFlow : ∀ ε ∈ ball (0 : ℂ) η, IsGeodesicFlowOn (g_off ε) R_hit 5 T_hit (γ_hit ε) ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε) ∧
      ∀ (p k : Point) (u : ℂ), ‖p‖ < R_hit → ‖k‖ < 5 → ‖u‖ < T_hit → ‖γ_hit ε p k u‖ < ρ₀)
    (hχA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => χ v.1 v.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) r))
    (hpb : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      g_raw ε y a b = pullback (χ ε) (g_off ε) y a b)
    (hrawDet : ∀ y ∈ ball (0 : MPt) r, (g_raw 0 y).det ≠ 0)
    (hxt : (∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      (∀ a b : Fin 6, AnalyticAt ℂ (fun v : ℂ × ℂ => U_tr v.1 v.2 a b) (0, t)) ∧
      x 0 t ∈ ball (0 : MPt) r ∧ χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀ ∧ s 0 t ∈ ball (0 : ℂ) T_hit ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun τ => (U_tr p.1 τ).mulVec u)
          (-trConn (p.1 * Λ) (g_raw p.1) (x p.1 p.2) (deriv (x p.1) p.2) ((U_tr p.1 p.2).mulVec u)) p.2)
    (hykA : ∀ a : Index, AnalyticAt ℂ (fun ε => y_star ε a) 0 ∧ AnalyticAt ℂ (fun ε => k_star ε a) 0)
    (hy0 : ‖y_star 0‖ < R_hit) (hk0 : ‖k_star 0‖ < 5)
    (hmatch_t : ∀ a : Index,
      jetTrunc N (fun ε => χ ε (x ε t) a) =
        jetTrunc N (fun ε => γ_hit ε (y_star ε) (k_star ε) (s ε t) a) ∧
      jetTrunc N (fun ε => deriv (fun τ => χ ε (x ε τ)) t a) =
        jetTrunc N (fun ε => deriv (s ε) t * deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t) a))
    (hB_an : ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => A_tr p.1 (y_star p.1) (k_star p.1) (s p.1 p.2) l m) (0, t))
    (hB_det : (A_tr 0 (y_star 0) (k_star 0) (s 0 t)).det ≠ 0)
    (hBinv_an : ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => (A_tr p.1 (y_star p.1) (k_star p.1) (s p.1 p.2))⁻¹ l m) (0, t))
    (hJ_an : ∀ c d : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => p59FderivMatrix (χ p.1) (x p.1 p.2) c d) (0, t))
    (hW_an : ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => (trFrameMat (p59FderivMatrix (χ p.1) (x p.1 p.2)) * U_tr p.1 p.2) l m) (0, t))
    (hγ_u_an : ∀ c : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => γ_hit p.1 (y_star p.1) (k_star p.1) p.2 c) (0, s 0 t))
    (a b : Fin 6) :
    jetTrunc N (fun ε => deriv (fun τ =>
      ((A_tr ε (y_star ε) (k_star ε) (s ε τ))⁻¹ *
        (trFrameMat (p59FderivMatrix (χ ε) (x ε τ)) * U_tr ε τ)) a b) t) = 0 := by
  let F : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε τ => trFrameMat (p59FderivMatrix (χ ε) (x ε τ))
  let W : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε τ => F ε τ * U_tr ε τ
  let B : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε τ => A_tr ε (y_star ε) (k_star ε) (s ε τ)
  let C_off : ℂ → Point → Point → Matrix (Fin 6) (Fin 6) ℂ := fun ε y v =>
    Matrix.of fun l k => trConn (ε * Λ) (g_off ε) y v (Pi.single k 1) l
  have hy1_an : ∀ c : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => χ p.1 (x p.1 p.2) c) (0, t) := fun c =>
    c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _)
      (c2_comp (hχA (0, x 0 t) ⟨mem_ball_self hη, hxt.2.2.2.1⟩) (analyticAt_fst.prod (AnalyticAt.pi hxt.1)))
  have hdy1_an : ∀ c : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (fun τ => χ p.1 (x p.1 τ)) p.2 c) (0, t) :=
    c2_param_deriv_pi_analyticAt jetCalc (x := fun ε τ => χ ε (x ε τ)) hy1_an
  have hy2_an : ∀ c : Index, AnalyticAt ℂ (fun ε => γ_hit ε (y_star ε) (k_star ε) (s ε t) c) 0 := fun c =>
    c2_comp (hγ_u_an c) (analyticAt_id.prod (c2_slice_eps hxt.2.1))
  have hdy2_an : ∀ c : Index, AnalyticAt ℂ (fun ε =>
      deriv (s ε) t * deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t) c) 0 := fun c =>
    (c2_slice_eps (c2_jt_param_deriv jetCalc hxt.2.1)).fun_mul
      (c2_comp (c2_param_deriv_pi_analyticAt jetCalc (x := fun ε τ => γ_hit ε (y_star ε) (k_star ε) τ) hγ_u_an c)
        (analyticAt_id.prod (c2_slice_eps hxt.2.1)))
  have hdM_ev := c2_tractor_hdM_ev trLin jetCalc hη hgA hgSym hFlow hχA hpb hrawDet
    hxt hykA hy0 hk0 hB_an hB_det hBinv_an hJ_an hy1_an a b
  let Y1 : ℂ → (Index ⊕ Index → ℂ) := fun ε => Sum.elim (χ ε (x ε t)) (deriv (fun τ => χ ε (x ε τ)) t)
  let Y2 : ℂ → (Index ⊕ Index → ℂ) := fun ε =>
    Sum.elim (γ_hit ε (y_star ε) (k_star ε) (s ε t))
      (deriv (s ε) t • deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t))
  have hY1A : AnalyticAt ℂ Y1 0 :=
    AnalyticAt.pi fun e => by cases e with | inl c => exact c2_slice_eps (hy1_an c) | inr c => exact c2_slice_eps (hdy1_an c)
  have hY2A : AnalyticAt ℂ Y2 0 :=
    AnalyticAt.pi fun e => by cases e with | inl c => exact hy2_an c | inr c => exact hdy2_an c
  have hjet_eq : jetTruncVec N Y1 = jetTruncVec N Y2 := by
    funext e; cases e with | inl c => exact (hmatch_t c).1 | inr c => exact (hmatch_t c).2
  have hY0_eq : Y2 0 = Y1 0 := funext fun e => by
    cases e with
    | inl c =>
      have h := (c2_jt_eq_iff jetCalc N _ _).1 (hmatch_t c).1 0 (Nat.zero_le N)
      simpa [Y1, Y2, ampTaylorCoeff, eq_comm] using h
    | inr c =>
      have h := (c2_jt_eq_iff jetCalc N _ _).1 (hmatch_t c).2 0 (Nat.zero_le N)
      simpa [Y1, Y2, ampTaylorCoeff, eq_comm] using h
  have hC_eq : ∀ l k : Fin 6,
      jetTrunc N (fun ε => C_off ε (χ ε (x ε t)) (deriv (fun τ => χ ε (x ε τ)) t) l k) =
        jetTrunc N (fun ε => C_off ε (γ_hit ε (y_star ε) (k_star ε) (s ε t))
          (deriv (s ε) t • deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t)) l k) := by
    intro l k
    let G : ℂ × (Index ⊕ Index → ℂ) → ℂ := fun p =>
      trConn (p.1 * Λ) (g_off p.1) (fun c => p.2 (.inl c)) (fun c => p.2 (.inr c)) (Pi.single k 1) l
    have hA_tr : AnalyticAt ℂ G (0, Y1 0) :=
      c2_param_trConn_analyticAt (Λ := Λ)
        (fun p q => hgA p q (0, χ 0 (x 0 t)) ⟨mem_ball_self hη, hxt.2.2.2.2.1⟩)
        (hgDet (χ 0 (x 0 t)) hxt.2.2.2.2.1) (Pi.single k 1) l (v₀ := deriv (fun τ => χ 0 (x 0 τ)) t)
    exact compCong (Index ⊕ Index) N G G Y1 Y2 hY1A hY2A hA_tr hA_tr
      (Filter.Eventually.of_forall fun _ => rfl) hjet_eq
  have hC1_e : ∀ l k : Fin 6, AnalyticAt ℂ (fun ε =>
      C_off ε (γ_hit ε (y_star ε) (k_star ε) (s ε t))
        (deriv (s ε) t • deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t)) l k) 0 := by
    intro l k
    let G : ℂ × (Index ⊕ Index → ℂ) → ℂ := fun p =>
      trConn (p.1 * Λ) (g_off p.1) (fun c => p.2 (.inl c)) (fun c => p.2 (.inr c)) (Pi.single k 1) l
    have hA_tr : AnalyticAt ℂ G (0, Y1 0) :=
      c2_param_trConn_analyticAt (Λ := Λ)
        (fun p q => hgA p q (0, χ 0 (x 0 t)) ⟨mem_ball_self hη, hxt.2.2.2.2.1⟩)
        (hgDet (χ 0 (x 0 t)) hxt.2.2.2.2.1) (Pi.single k 1) l (v₀ := deriv (fun τ => χ 0 (x 0 τ)) t)
    have hfun : (fun ε => C_off ε (γ_hit ε (y_star ε) (k_star ε) (s ε t))
        (deriv (s ε) t • deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t)) l k) = fun ε => G (ε, Y2 ε) :=
      funext fun ε => rfl
    rw [hfun]
    exact c2_comp hA_tr (analyticAt_id.prod hY2A) (Prod.ext rfl hY0_eq)
  have hC2_e : ∀ l k : Fin 6, AnalyticAt ℂ (fun ε =>
      C_off ε (χ ε (x ε t)) (deriv (fun τ => χ ε (x ε τ)) t) l k) 0 := by
    intro l k
    let G : ℂ × (Index ⊕ Index → ℂ) → ℂ := fun p =>
      trConn (p.1 * Λ) (g_off p.1) (fun c => p.2 (.inl c)) (fun c => p.2 (.inr c)) (Pi.single k 1) l
    have hA_tr : AnalyticAt ℂ G (0, Y1 0) :=
      c2_param_trConn_analyticAt (Λ := Λ)
        (fun p q => hgA p q (0, χ 0 (x 0 t)) ⟨mem_ball_self hη, hxt.2.2.2.2.1⟩)
        (hgDet (χ 0 (x 0 t)) hxt.2.2.2.2.1) (Pi.single k 1) l (v₀ := deriv (fun τ => χ 0 (x 0 τ)) t)
    have hfun : (fun ε => C_off ε (χ ε (x ε t)) (deriv (fun τ => χ ε (x ε τ)) t) l k) = fun ε => G (ε, Y1 ε) :=
      funext fun ε => rfl
    rw [hfun]
    exact c2_comp hA_tr (analyticAt_id.prod hY1A)
  show jetTrunc N (fun ε => deriv (fun τ => ((B ε τ)⁻¹ * W ε τ) a b) t) = 0
  rw [c2_jt_congr jetCalc N hdM_ev]
  have hmat : (fun ε => ((B ε t)⁻¹ *
      (C_off ε (γ_hit ε (y_star ε) (k_star ε) (s ε t))
          (deriv (s ε) t • deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t)) -
        C_off ε (χ ε (x ε t)) (deriv (fun τ => χ ε (x ε τ)) t)) * W ε t) a b) =
      fun ε => ∑ q : Fin 6, (∑ r : Fin 6, (B ε t)⁻¹ a r *
        (C_off ε (γ_hit ε (y_star ε) (k_star ε) (s ε t))
            (deriv (s ε) t • deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t)) r q -
          C_off ε (χ ε (x ε t)) (deriv (fun τ => χ ε (x ε τ)) t) r q)) * W ε t q b :=
    funext fun ε => by rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun q _ => by rw [Matrix.mul_apply]; rfl
  rw [hmat]
  rw [c2_jt_sum jetCalc N Finset.univ _ (fun q _ =>
    (Finset.analyticAt_fun_sum Finset.univ fun r _ =>
      (c2_slice_eps (hBinv_an a r)).fun_mul ((hC1_e r q).fun_sub (hC2_e r q))).fun_mul
      (c2_slice_eps (hW_an q b)))]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [c2_jt_mul jetCalc N (Finset.analyticAt_fun_sum Finset.univ fun r _ =>
      (c2_slice_eps (hBinv_an a r)).fun_mul ((hC1_e r q).fun_sub (hC2_e r q)))
      (c2_slice_eps (hW_an q b)),
    c2_jt_sum jetCalc N Finset.univ _ (fun r _ =>
      (c2_slice_eps (hBinv_an a r)).fun_mul ((hC1_e r q).fun_sub (hC2_e r q)))]
  have hsum0 : ∑ r : Fin 6, jetTrunc N (fun ε => (B ε t)⁻¹ a r *
      (C_off ε (γ_hit ε (y_star ε) (k_star ε) (s ε t))
          (deriv (s ε) t • deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t)) r q -
        C_off ε (χ ε (x ε t)) (deriv (fun τ => χ ε (x ε τ)) t) r q)) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [c2_jt_mul jetCalc N (c2_slice_eps (hBinv_an a r)) ((hC1_e r q).fun_sub (hC2_e r q)),
      c2_jt_sub jetCalc N (hC1_e r q) (hC2_e r q), hC_eq r q, sub_self, mul_zero]
  rw [hsum0, zero_mul]

private theorem c2_tractor_transport_intertwine
    (trLin : T_4_2_tractor_linear)
    (trPar : T_4_2_tractor_transport_parallel)
    (cocycle : T_5_4_strict_bundle_transport_cocycle_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent)
    (N : ℕ) (Λ : ℂ) (U : Set ℂ) (t₀ : ℂ) (η r ρ₀ R_hit T_hit : ℝ)
    (g_raw g_off : ℂ → MetricField) (χ : ℂ → MPt → MPt)
    (γ_hit : ℂ → Point → Point → ℂ → Point)
    (A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (x : ℂ → ℂ → MPt) (s : ℂ → ℂ → ℂ) (y_star k_star : ℂ → MPt)
    (U_tr : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hUo : IsOpen U) (hUp : IsPreconnected U) (ht₀ : t₀ ∈ U)
    (hη : 0 < η) (hr : 0 < r) (hR : 0 < R_hit) (hRρ : R_hit < ρ₀) (hT : 0 < T_hit)
    (hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀))
    (hgDet : ∀ y ∈ ball (0 : Point) ρ₀, (g_off 0 y).det ≠ 0)
    (hgSym : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : Point) ρ₀, ∀ a b : Index, g_off ε y a b = g_off ε y b a)
    (hFlow : ∀ ε ∈ ball (0 : ℂ) η, IsGeodesicFlowOn (g_off ε) R_hit 5 T_hit (γ_hit ε) ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε) ∧
      ∀ (p k : Point) (u : ℂ), ‖p‖ < R_hit → ‖k‖ < 5 → ‖u‖ < T_hit → ‖γ_hit ε p k u‖ < ρ₀)
    (hγA : AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hAA : ∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit))
    (hχA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => χ v.1 v.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) r))
    (hpb : ∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      g_raw ε y a b = pullback (χ ε) (g_off ε) y a b)
    (hrawDet : ∀ y ∈ ball (0 : MPt) r, (g_raw 0 y).det ≠ 0)
    (hxU : ∀ t ∈ U, (∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      (∀ a b : Fin 6, AnalyticAt ℂ (fun v : ℂ × ℂ => U_tr v.1 v.2 a b) (0, t)) ∧
      x 0 t ∈ ball (0 : MPt) r ∧ χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀ ∧ s 0 t ∈ ball (0 : ℂ) T_hit ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun τ => (U_tr p.1 τ).mulVec u)
          (-trConn (p.1 * Λ) (g_raw p.1) (x p.1 p.2) (deriv (x p.1) p.2) ((U_tr p.1 p.2).mulVec u)) p.2)
    (hykA : ∀ a : Index, AnalyticAt ℂ (fun ε => y_star ε a) 0 ∧ AnalyticAt ℂ (fun ε => k_star ε a) 0)
    (hy0 : ‖y_star 0‖ < R_hit) (hk0 : ‖k_star 0‖ < 5)
    (hs0 : jetTrunc N (fun ε => s ε t₀) = 0)
    (hmatch : ∀ t ∈ U, ∀ a : Index,
      jetTrunc N (fun ε => χ ε (x ε t) a) =
        jetTrunc N (fun ε => γ_hit ε (y_star ε) (k_star ε) (s ε t) a) ∧
      jetTrunc N (fun ε => deriv (fun τ => χ ε (x ε τ)) t a) =
        jetTrunc N (fun ε => deriv (s ε) t * deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t) a)) :
    ∀ t ∈ U, ∀ a b : Fin 6,
      jetTrunc N (fun ε => (trFrameMat (p59FderivMatrix (χ ε) (x ε t)) * U_tr ε t) a b) =
        jetTrunc N (fun ε =>
          (A_tr ε (y_star ε) (k_star ε) (s ε t) *
            trFrameMat (p59FderivMatrix (χ ε) (x ε t₀)) * U_tr ε t₀) a b) := by
  let _ := hr; let _ := hR; let _ := hT
  let F : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε t => trFrameMat (p59FderivMatrix (χ ε) (x ε t))
  let W : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε t => F ε t * U_tr ε t
  let B : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε t => A_tr ε (y_star ε) (k_star ε) (s ε t)
  let M : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε t => (B ε t)⁻¹ * W ε t
  have hA_u_an : ∀ u ∈ ball (0 : ℂ) T_hit, ∀ l m : Fin 6,
      AnalyticAt ℂ (fun p : ℂ × ℂ => A_tr p.1 (y_star p.1) (k_star p.1) p.2 l m) (0, u) := by
    intro u hu l m
    have hdom : ((0 : ℂ), (y_star 0, k_star 0, u)) ∈ ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit :=
      ⟨mem_ball_self hη, hy0, hk0, mem_ball_zero_iff.mp hu⟩
    have hyA : AnalyticAt ℂ (fun p : ℂ × ℂ => y_star p.1) (0, u) :=
      c2_comp (AnalyticAt.pi fun c => (hykA c).1) (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0, u))
    have hkA : AnalyticAt ℂ (fun p : ℂ × ℂ => k_star p.1) (0, u) :=
      c2_comp (AnalyticAt.pi fun c => (hykA c).2) (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0, u))
    exact c2_comp (hAA l m _ hdom) (analyticAt_fst.prod (hyA.prod (hkA.prod analyticAt_snd)))
  have hB_an : ∀ t ∈ U, ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => B p.1 p.2 l m) (0, t) :=
    fun t ht l m => c2_comp (hA_u_an (s 0 t) (hxU t ht).2.2.2.2.2.1 l m)
      (analyticAt_fst.prod (hxU t ht).2.1)
  have hB_det : ∀ t ∈ U, (B 0 t).det ≠ 0 := by
    intro t ht
    have hfl0 := hFlow 0 (mem_ball_self hη)
    have hpar := trPar (0 * Λ) (g_off 0) (γ_hit 0) (A_tr 0) ρ₀ R_hit 5 T_hit
      (fun y hy => ⟨fun a b => c2_slice_snd (hgA a b (0, y) ⟨mem_ball_self hη, mem_ball_zero_iff.2 hy⟩),
        fun a b => hgSym 0 (mem_ball_self hη) y (mem_ball_zero_iff.2 hy) a b,
        hgDet y (mem_ball_zero_iff.2 hy)⟩)
      hfl0.1 hfl0.2.1 hfl0.2.2 (y_star 0) (k_star 0) hy0 hk0
    have hform := hpar.1 (s 0 t) (mem_ball_zero_iff.mp (hxU t ht).2.2.2.2.2.1)
    have hdet_y : (trFormMatAt (g_off 0 (y_star 0))).det ≠ 0 :=
      c2_trFormMatAt_det_ne_zero (hgDet (y_star 0) (mem_ball_zero_iff.2 (hy0.trans hRρ)))
    intro h0
    have h1 := congrArg Matrix.det hform
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at h1
    exact hdet_y h1.symm
  have hBinv_an : ∀ t ∈ U, ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => (B p.1 p.2)⁻¹ l m) (0, t) :=
    fun t ht l m => AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × ℂ => B p.1 p.2)
      (hB_an t ht) (hB_det t ht) l m
  have hJ_an : ∀ t ∈ U, ∀ c d : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => p59FderivMatrix (χ p.1) (x p.1 p.2) c d) (0, t) := by
    intro t ht c d
    have hcomp : AnalyticAt ℂ (fun p : ℂ × MPt => χ p.1 p.2 c) (0, x 0 t) :=
      c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _)
        (hχA (0, x 0 t) ⟨mem_ball_self hη, (hxU t ht).2.2.2.1⟩)
    have hpd : AnalyticAt ℂ (fun p : ℂ × MPt => p59FderivMatrix (χ p.1) p.2 c d) (0, x 0 t) := by
      refine (c2_param_coordPartial_analyticAt hcomp d).congr ?_
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hη, (hxU t ht).2.2.2.1⟩] with p hp
      have hχd : DifferentiableAt ℂ (χ p.1) p.2 := (c2_slice_snd (hχA p hp)).differentiableAt
      have hcd : DifferentiableAt ℂ (fun u => χ p.1 u c) p.2 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).differentiableAt).comp p.2 hχd
      rw [coordPartial_eq_fderiv _ p.2 hcd d]
      have hf := congrArg (fun L : MPt →L[ℂ] ℂ => L (Pi.single d 1))
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).hasFDerivAt.comp p.2 hχd.hasFDerivAt).fderiv
      exact hf
    exact c2_comp hpd (analyticAt_fst.prod (AnalyticAt.pi (hxU t ht).1))
  have hF_an : ∀ t ∈ U, ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2 l m) (0, t) := by
    intro t ht l m
    show AnalyticAt ℂ (fun p : ℂ × ℂ => trFrame (p59FderivMatrix (χ p.1) (x p.1 p.2)) (Pi.single m 1) l) (0, t)
    unfold trFrame trVec
    split_ifs
    · exact analyticAt_const
    · exact analyticAt_const
    · exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hJ_an t ht (trUnIdx l) c).fun_mul analyticAt_const
  have hW_an : ∀ t ∈ U, ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => W p.1 p.2 l m) (0, t) :=
    fun t ht l m => Finset.analyticAt_fun_sum Finset.univ fun r _ => (hF_an t ht l r).fun_mul ((hxU t ht).2.2.1 r m)
  have hM_an : ∀ t ∈ U, ∀ l m : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => M p.1 p.2 l m) (0, t) :=
    fun t ht l m => Finset.analyticAt_fun_sum Finset.univ fun r _ => (hBinv_an t ht l r).fun_mul (hW_an t ht r m)
  have hγ_u_an : ∀ u ∈ ball (0 : ℂ) T_hit, ∀ c : Index,
      AnalyticAt ℂ (fun p : ℂ × ℂ => γ_hit p.1 (y_star p.1) (k_star p.1) p.2 c) (0, u) := by
    intro u hu c
    have hdom : ((0 : ℂ), (y_star 0, k_star 0, u)) ∈ ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit :=
      ⟨mem_ball_self hη, hy0, hk0, mem_ball_zero_iff.mp hu⟩
    have hyA : AnalyticAt ℂ (fun p : ℂ × ℂ => y_star p.1) (0, u) :=
      c2_comp (AnalyticAt.pi fun a => (hykA a).1) (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0, u))
    have hkA : AnalyticAt ℂ (fun p : ℂ × ℂ => k_star p.1) (0, u) :=
      c2_comp (AnalyticAt.pi fun a => (hykA a).2) (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0, u))
    exact c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).analyticAt _)
      (c2_comp (hγA _ hdom) (analyticAt_fst.prod (hyA.prod (hkA.prod analyticAt_snd))))
  have hdM_zero : ∀ t ∈ U, ∀ a b : Fin 6, jetTrunc N (fun ε => deriv (fun τ => M ε τ a b) t) = 0 :=
    fun t ht a b => c2_tractor_hdM_zero trLin jetCalc compCong hη hgA hgDet hgSym hFlow hχA hpb hrawDet
      (hxU t ht) hykA hy0 hk0 (hmatch t ht) (hB_an t ht) (hB_det t ht) (hBinv_an t ht) (hJ_an t ht)
      (hW_an t ht) (hγ_u_an (s 0 t) (hxU t ht).2.2.2.2.2.1) a b
  have hM_const : ∀ t ∈ U, ∀ a b : Fin 6, jetTrunc N (fun ε => M ε t a b) = jetTrunc N (fun ε => M ε t₀ a b) := by
    intro t ht a b
    have h0 := cocycle.1 N hUo hUp ht₀ (F := fun p : ℂ × ℂ => M p.1 p.2 a b - M p.1 t₀ a b)
      (fun τ hτ => (hM_an τ hτ a b).fun_sub
        (c2_comp (c2_slice_eps (hM_an t₀ ht₀ a b)) (analyticAt_fst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) (0, τ))))
      (by simp only [sub_self]; exact c2_jt_zero jetCalc N)
      (fun τ hτ => by
        have hdv : (fun ε => deriv (fun u => M ε u a b - M ε t₀ a b) τ) = fun ε => deriv (fun u => M ε u a b) τ :=
          funext fun ε => deriv_sub_const _
        rw [hdv]; exact hdM_zero τ hτ a b) t ht
    rw [c2_jt_sub jetCalc N (c2_slice_eps (hM_an t ht a b)) (c2_slice_eps (hM_an t₀ ht₀ a b))] at h0
    exact sub_eq_zero.mp h0
  have hB0_one : ∀ a b : Fin 6, jetTrunc N (fun ε => B ε t₀ a b) = jetTrunc N (fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) a b) := by
    intro a b
    have hs0_eq : jetTruncVec N (fun ε (_ : Fin 1) => s ε t₀) = jetTruncVec N (fun _ (_ : Fin 1) => (0 : ℂ)) :=
      funext fun _ => hs0.trans (c2_jt_zero jetCalc N).symm
    have hproj1 : AnalyticAt ℂ (fun p : ℂ × (Fin 1 → ℂ) => (p.1, p.2 0)) (0, fun _ => s 0 t₀) :=
      analyticAt_fst.prod (c2_comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt _) analyticAt_snd)
    have hcomp := compCong (Fin 1) N
      (fun p => A_tr p.1 (y_star p.1) (k_star p.1) (p.2 0) a b)
      (fun p => A_tr p.1 (y_star p.1) (k_star p.1) (p.2 0) a b)
      (fun ε _ => s ε t₀) (fun _ _ => 0)
      (AnalyticAt.pi fun _ => c2_slice_eps (hxU t₀ ht₀).2.1) analyticAt_const
      (c2_comp (hA_u_an (s 0 t₀) (hxU t₀ ht₀).2.2.2.2.2.1 a b) hproj1)
      (c2_comp (hA_u_an (s 0 t₀) (hxU t₀ ht₀).2.2.2.2.2.1 a b) hproj1)
      (Filter.Eventually.of_forall fun _ => rfl) hs0_eq
    have h0_ev : (fun ε => A_tr ε (y_star ε) (k_star ε) 0 a b) =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) a b := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hη),
        (AnalyticAt.pi fun c => (hykA c).1).continuousAt.norm.eventually (Iio_mem_nhds hy0),
        (AnalyticAt.pi fun c => (hykA c).2).continuousAt.norm.eventually (Iio_mem_nhds hk0)] with ε hε hyε hkε
      exact congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M a b) ((hFlow ε hε).2.1.2 (y_star ε) (k_star ε) hyε hkε).1
    exact hcomp.trans (c2_jt_congr jetCalc N h0_ev)
  have hM0_W0 : ∀ a b : Fin 6, jetTrunc N (fun ε => M ε t₀ a b) = jetTrunc N (fun ε => W ε t₀ a b) := by
    intro a b
    have hev : (fun ε => W ε t₀ a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => ∑ r : Fin 6, B ε t₀ a r * M ε t₀ r b := by
      filter_upwards [(AnalyticMatrixInverse.analyticAt_det (fun ε => B ε t₀)
        (fun l m => c2_slice_eps (hB_an t₀ ht₀ l m))).continuousAt.eventually_ne (hB_det t₀ ht₀)] with ε hdetε
      have h : B ε t₀ * M ε t₀ = W ε t₀ := by
        simp only [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (B ε t₀) (isUnit_iff_ne_zero.2 hdetε), Matrix.one_mul]
      exact (congrArg (fun A : Matrix (Fin 6) (Fin 6) ℂ => A a b) h).symm
    symm
    rw [c2_jt_congr jetCalc N hev,
      c2_jt_sum jetCalc N Finset.univ _ (fun r _ =>
        (c2_slice_eps (hB_an t₀ ht₀ a r)).fun_mul (c2_slice_eps (hM_an t₀ ht₀ r b)))]
    have hsum : ∑ r : Fin 6, jetTrunc N (fun ε => B ε t₀ a r * M ε t₀ r b) =
        ∑ r : Fin 6, jetTrunc N (fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) a r) * jetTrunc N (fun ε => M ε t₀ r b) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [c2_jt_mul jetCalc N (c2_slice_eps (hB_an t₀ ht₀ a r)) (c2_slice_eps (hM_an t₀ ht₀ r b)), hB0_one a r]
    rw [hsum, Finset.sum_eq_single a]
    · rw [Matrix.one_apply_eq, c2_jt_one jetCalc N, one_mul]
    · intro r _ hra; rw [Matrix.one_apply_ne hra.symm, c2_jt_zero jetCalc N, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  intro t ht a b
  have hev : (fun ε => W ε t a b) =ᶠ[𝓝 (0 : ℂ)] fun ε => ∑ r : Fin 6, B ε t a r * M ε t r b := by
    filter_upwards [(AnalyticMatrixInverse.analyticAt_det (fun ε => B ε t)
      (fun l m => c2_slice_eps (hB_an t ht l m))).continuousAt.eventually_ne (hB_det t ht)] with ε hdetε
    have h : B ε t * M ε t = W ε t := by
      simp only [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (B ε t) (isUnit_iff_ne_zero.2 hdetε), Matrix.one_mul]
    exact (congrArg (fun A : Matrix (Fin 6) (Fin 6) ℂ => A a b) h).symm
  have hassoc : (fun ε => (A_tr ε (y_star ε) (k_star ε) (s ε t) *
      trFrameMat (p59FderivMatrix (χ ε) (x ε t₀)) * U_tr ε t₀) a b) =
      fun ε => ∑ r : Fin 6, B ε t a r * W ε t₀ r b :=
    funext fun ε => by rw [Matrix.mul_assoc]; rfl
  rw [hassoc]
  show jetTrunc N (fun ε => W ε t a b) = _
  rw [c2_jt_congr jetCalc N hev,
    c2_jt_sum jetCalc N Finset.univ _ (fun r _ =>
      (c2_slice_eps (hB_an t ht a r)).fun_mul (c2_slice_eps (hM_an t ht r b))),
    c2_jt_sum jetCalc N Finset.univ _ (fun r _ =>
      (c2_slice_eps (hB_an t ht a r)).fun_mul (c2_slice_eps (hW_an t₀ ht₀ r b)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [c2_jt_mul jetCalc N (c2_slice_eps (hB_an t ht a r)) (c2_slice_eps (hM_an t ht r b)),
    c2_jt_mul jetCalc N (c2_slice_eps (hB_an t ht a r)) (c2_slice_eps (hW_an t₀ ht₀ r b)),
    hM_const t ht r b, hM0_W0 r b]

/-! ### Part 5: Clause (4) — Flat-limit Moser identity -/

private theorem c2_flat_prescribed_moser_id
    (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (hP : IsGenerationPresentation P)
    (hPM : IsPrescribedMoser P (hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart) D Y) :
    ∀ i, ∀ z ∈ D.chart i,
      storedMoser Y i false z = generationFlatToPhysical z ∧
      storedMoser Y i true (generationFlatToPhysical z) = z := by
  obtain ⟨flow, field, hflow⟩ := hPM
  obtain ⟨δ₀, R₀, hδ₀, hR₀, hflat⟩ := hP.2.2.2.2.2.2
  have htoPhys : ∀ i, P.toPhysical i = generationFlatToPhysical := fun i => by rw [hP.2.2.2.2.1]
  have hform_eq : ∀ i (u : P9Pt),
      (generationHilbertFrameSign i •
        hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i (P.toPhysical i u)).comp
        (fderiv ℂ (P.toPhysical i) u) = k5AlphaCLM u := by
    intro i u
    ext v
    have hfp_an : AnalyticOnNhd ℂ generationFlatToPhysical Set.univ := fun w _ => by
      refine AnalyticAt.pi fun q => ?_
      fin_cases q
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (3 : Fin 5)).analyticAt w).neg
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5)).analyticAt w
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5)).analyticAt w).fun_add
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).analyticAt w).fun_mul
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (3 : Fin 5)).analyticAt w))
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticAt w).neg
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).analyticAt w).neg
    have hlhs_an : AnalyticOnNhd ℂ (fun w : P9Pt =>
        (generationHilbertFrameSign i •
          hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i (P.toPhysical i w)).comp
          (fderiv ℂ (P.toPhysical i) w) v) Set.univ := by
      intro w _
      rw [htoPhys i]
      have hfd_an : AnalyticAt ℂ (fun y : P9Pt => fderiv ℂ generationFlatToPhysical y v) w :=
        c2_comp ((ContinuousLinearMap.apply ℂ P9Pt v).analyticAt _) (hfp_an w trivial).fderiv
      have hcov_an : ∀ q : Index, AnalyticAt ℂ (fun y : P9Pt =>
          hilbertCovec (fun _ => FixedTangent.metric) (fun _ => 1) (P.physicalChart i)
            (generationFlatToPhysical y) q) w := fun q => by
        have heq : (fun y : P9Pt => hilbertCovec (fun _ => FixedTangent.metric) (fun _ => 1) (P.physicalChart i)
              (generationFlatToPhysical y) q) =
            fun y : P9Pt => ∑ p : Index, nullDir (P.physicalChart i) (hitDir (generationFlatToPhysical y)) p *
              FixedTangent.metric p q :=
          funext fun y => by simp only [hilbertCovec, canonDir, Matrix.one_mulVec]
        rw [heq]
        refine Finset.analyticAt_fun_sum Finset.univ fun p _ => ?_
        have h1 : AnalyticAt ℂ (fun y : P9Pt => p1Spinor (P.physicalChart i).1 (generationFlatToPhysical y 3) p.1) w := by
          unfold p1Spinor; split_ifs
          · exact analyticAt_const
          · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticAt w).neg
        have h2 : AnalyticAt ℂ (fun y : P9Pt => p1Spinor (P.physicalChart i).2 (generationFlatToPhysical y 4) p.2) w := by
          unfold p1Spinor; split_ifs
          · exact analyticAt_const
          · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)).analyticAt w).neg
        exact (h1.fun_mul h2).fun_mul analyticAt_const
      have heval : (fun y : P9Pt =>
          (generationHilbertFrameSign i •
            hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i
              (generationFlatToPhysical y)).comp (fderiv ℂ generationFlatToPhysical y) v) =
          fun y : P9Pt => generationHilbertFrameSign i *
            ∑ q : Index, hilbertCovec (fun _ => FixedTangent.metric) (fun _ => 1) (P.physicalChart i)
              (generationFlatToPhysical y) q * hitCoordCLM (P.physicalChart i) q
              (fderiv ℂ generationFlatToPhysical y v) :=
        funext fun y => by
          simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, hilbertForm,
            _root_.sum_apply, smul_eq_mul]
      rw [heval]
      exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun q _ =>
        (hcov_an q).fun_mul (c2_comp ((hitCoordCLM (P.physicalChart i) q).analyticAt _) hfd_an))
    have hrhs_an : AnalyticOnNhd ℂ (fun w : P9Pt => k5AlphaCLM w v) Set.univ := fun w _ => by
      change AnalyticAt ℂ (fun y : P9Pt => v 0 + y 2 * v 1 + y 3 * v 4) w
      exact (analyticAt_const.fun_add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticAt w).fun_mul analyticAt_const)).fun_add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (3 : Fin 5)).analyticAt w).fun_mul analyticAt_const)
    have htube_open : IsOpen (k5Tube δ₀ R₀) := by
      have hc : ∀ q : Fin 5, Continuous (fun x : P9Pt => ‖x q‖) := fun q => (continuous_apply q).norm
      exact (isOpen_lt (hc 0) continuous_const).inter
        ((isOpen_lt (hc 1) continuous_const).inter
          ((isOpen_lt (hc 3) continuous_const).inter
            ((isOpen_lt (hc 2) continuous_const).inter (isOpen_lt (hc 4) continuous_const))))
    have h0_mem : (0 : P9Pt) ∈ k5Tube δ₀ R₀ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hδ₀, zero_lt_one.trans hR₀]
    have hev : (fun w : P9Pt =>
        (generationHilbertFrameSign i •
          hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i (P.toPhysical i w)).comp
          (fderiv ℂ (P.toPhysical i) w) v) =ᶠ[𝓝 (0 : P9Pt)] fun w => k5AlphaCLM w v :=
      Filter.eventually_of_mem (htube_open.mem_nhds h0_mem) fun w hw =>
        congrArg (fun L : P9Pt →L[ℂ] ℂ => L v) ((hflat i).2 w hw).2.2
    exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an isPreconnected_univ trivial hev trivial
  have hnondeg : ∀ (u w : P9Pt), k5AlphaCLM u w = 0 →
      (∀ v : P9Pt, k5AlphaCLM u v = 0 → formDeriv k5AlphaCLM u w v = 0) → w = 0 := by
    intro u w hkw hdk
    have hfd_k5 : ∀ a b : P9Pt, fderiv ℂ k5AlphaCLM u a b = a 2 * b 1 + a 3 * b 4 := by
      intro a b
      let L : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ) :=
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5))
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5))) +
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (3 : Fin 5))
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (4 : Fin 5)))
      have hk : k5AlphaCLM = fun y => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5)) + L y := by
        ext y v; simp [k5AlphaCLM, L]; ring
      have hhd : HasFDerivAt k5AlphaCLM L u := by
        rw [hk]; exact (L.hasFDerivAt (x := u)).const_add (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5))
      rw [hhd.fderiv]; simp [L]
    have hfd_eq : ∀ v : P9Pt, formDeriv k5AlphaCLM u w v = (w 2 * v 1 + w 3 * v 4) - (v 2 * w 1 + v 3 * w 4) :=
      fun v => by simp [formDeriv, hfd_k5]
    have hw2 : w 2 = 0 := by
      have h := hdk ![-u 2, 1, 0, 0, 0] (by simp [k5AlphaCLM])
      rw [hfd_eq] at h; simpa using h
    have hw1 : w 1 = 0 := by
      have h := hdk ![0, 0, 1, 0, 0] (by simp [k5AlphaCLM])
      rw [hfd_eq] at h; simpa using h
    have hw4 : w 4 = 0 := by
      have h := hdk ![0, 0, 0, 1, 0] (by simp [k5AlphaCLM])
      rw [hfd_eq] at h; simpa using h
    have hw3 : w 3 = 0 := by
      have h := hdk ![-u 3, 0, 0, 0, 1] (by simp [k5AlphaCLM])
      rw [hfd_eq] at h; simpa using h
    have hw0 : w 0 = 0 := by
      simp only [k5AlphaCLM, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, hw1, hw4, mul_zero, add_zero] at hkw
      exact hkw
    funext q; fin_cases q <;> assumption
  intro i z hz
  obtain ⟨hf0, hf1, hinv, _, _, _, hode⟩ := hflow i z hz
  have hzero_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => flow i s z) 0 t := by
    intro t ht
    obtain ⟨_, hd, hk, hdk⟩ := hode t ht
    have hform_id : (fun w : P9Pt => k5AlphaCLM w + (t : ℂ) •
        (((generationHilbertFrameSign i •
          hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i (P.toPhysical i w)).comp
          (fderiv ℂ (P.toPhysical i) w)) - k5AlphaCLM w)) = k5AlphaCLM :=
      funext fun w => by rw [hform_eq i w, sub_self, smul_zero, add_zero]
    rw [hform_id] at hk hdk
    have hfield0 : field i t (flow i t z) = 0 :=
      hnondeg (flow i t z) (field i t (flow i t z)) hk fun v hv => by
        simp [hdk v hv, hform_eq i (flow i t z)]
    rwa [hfield0] at hd
  have hflow_const : flow i 1 z = flow i 0 z :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hzero_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hzero_deriv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc zero_lt_one t ht)]
        ext v; simp)
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  rw [hflow_const, hf0, htoPhys i] at hf1
  exact ⟨hf1.symm, by rw [hf1]; exact hinv⟩

theorem S_5_9_isometry_geodesic_tractor_v1_v1
    (trLin : T_4_2_tractor_linear)
    (trPar : T_4_2_tractor_transport_parallel)
    (cocycle : T_5_4_strict_bundle_transport_cocycle_v1)
    (jetCalc : T_5_ft14_step_jet_calculus_v1)
    (compCong : T_6_jet_multivariate_comp_congruent) :
    T_5_9_isometry_geodesic_tractor_v1 :=
  ⟨fun Λ g_off g_raw χ x t hχ hg hsym hpb hdet hx =>
      c2_isometry_pushforward trLin jetCalc Λ g_off g_raw χ x t hχ hg hsym hpb hdet hx,
   fun N U t₀ η r ρ₀ R_hit T_hit g_aux g_raw g_off σ χ γ_hit x s y_star k_star c_slope v_scale
      hUo hUp ht₀ hη hr hR hRρ hT hgA hg0 hgSym hGeo hγA hχA hpb hrawDet hauxA hσA hauxCong
      hxsA hykA hy0 hk0 hcA hc0 hvA hv0 hray hs0 hyInit hdyInit hdsInit =>
      c2_conformal_null_geodesic_match trLin cocycle jetCalc compCong N U t₀ η r ρ₀ R_hit T_hit
        g_aux g_raw g_off σ χ γ_hit x s y_star k_star c_slope v_scale
        hUo hUp ht₀ hη hr hR hRρ hT hgA hg0 hgSym hGeo hγA hχA hpb hrawDet hauxA hσA hauxCong
        hxsA hykA hy0 hk0 hcA hc0 hvA hv0 hray hs0 hyInit hdyInit hdsInit,
   fun N Λ U t₀ η r ρ₀ R_hit T_hit g_raw g_off χ γ_hit A_tr x s y_star k_star U_tr
      hUo hUp ht₀ hη hr hR hRρ hT hgA hgDet hgSym hFlow hγA hAA hχA hpb hrawDet hxU hykA hy0 hk0
      hs0 hmatch =>
      c2_tractor_transport_intertwine trLin trPar cocycle jetCalc compCong N Λ U t₀ η r ρ₀ R_hit T_hit
        g_raw g_off χ γ_hit A_tr x s y_star k_star U_tr
        hUo hUp ht₀ hη hr hR hRρ hT hgA hgDet hgSym hFlow hγA hAA hχA hpb hrawDet hxU hykA hy0 hk0
        hs0 hmatch,
   fun P D Y hP hPM => c2_flat_prescribed_moser_id P D Y hP hPM⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
