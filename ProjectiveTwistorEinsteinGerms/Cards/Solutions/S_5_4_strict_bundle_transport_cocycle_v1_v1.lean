module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_bundle_transport_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_ray_tractor_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_local_moving_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_4_strict_bundle_transport_cocycle_v1` (Section 5, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open MultiParameterNativeJets
open scoped Topology BigOperators

private class BundleCocHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_4_strict_ray_tractor_transport_v1 [h : BundleCocHyp T_5_4_strict_ray_tractor_transport_v1] : T_5_4_strict_ray_tractor_transport_v1 := h.out
private abbrev C_5_7_strict_contact_multiplier_v1 [h : BundleCocHyp T_5_7_strict_contact_multiplier_v1] : T_5_7_strict_contact_multiplier_v1 := h.out
private abbrev C_4_2_tractor_linear [h : BundleCocHyp T_4_2_tractor_linear] : T_4_2_tractor_linear := h.out
private abbrev C_holo_linear_ode_star [h : BundleCocHyp T_holo_linear_ode_star] : T_holo_linear_ode_star := h.out
private abbrev C_holo_osgood [h : BundleCocHyp T_holo_osgood] : T_holo_osgood := h.out
private abbrev C_5_ft14_step_jet_calculus_v1 [h : BundleCocHyp T_5_ft14_step_jet_calculus_v1] : T_5_ft14_step_jet_calculus_v1 := h.out
private abbrev C_5_moser_local_moving_contact_v1 [h : BundleCocHyp T_5_moser_local_moving_contact_v1] : T_5_moser_local_moving_contact_v1 := h.out
private abbrev C_5_1_flat_transition_analytic_at [h : BundleCocHyp T_5_1_flat_transition_analytic_at] : T_5_1_flat_transition_analytic_at := h.out
private abbrev C_5_jet_coeff_basic [h : BundleCocHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := h.out
private abbrev C_6_amp_coeff_spatial_deriv [h : BundleCocHyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := h.out
private abbrev C_6_jet_coeff_trunc_formula [h : BundleCocHyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := h.out
private abbrev C_6_jet_multivariate_comp_inner [h : BundleCocHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := h.out
private abbrev C_6_jet_trunc_residue [h : BundleCocHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := h.out
private abbrev C_5_flat_charts_cocycle [h : BundleCocHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := h.out

private def trConnMat (lam : ℂ) (g : MetricField) (x v : Point) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun l k => trConn lam g x v (Pi.single k 1) l

private theorem trConnMat_mulVec [BundleCocHyp T_4_2_tractor_linear]
    (lam : ℂ) (g : MetricField) (x v : Point) (u : Fin 6 → ℂ) :
    (trConnMat lam g x v).mulVec u = trConn lam g x v u := by
  funext l
  rw [C_4_2_tractor_linear.2.2.2.2.1 lam g x v u l]
  rfl

private theorem strict_jetLift_algebraMap (N : ℕ) (c ε : ℂ) :
    jetLift N (algebraMap ℂ (JetAlgebra N) c) ε = c := by
  unfold jetLift coefficientPolynomial
  change (AdjoinRoot.modByMonicHom (vanishingPolynomial_monic N)
    (AdjoinRoot.mk (vanishingPolynomial N) (Polynomial.C c))).eval ε = c
  rw [AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff (vanishingPolynomial_monic N)).2]
  · exact Polynomial.eval_C
  · exact lt_of_le_of_lt Polynomial.degree_C_le (by
      rw [vanishingPolynomial, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.2 (Nat.succ_pos N))

private theorem rtbc_hasDerivAt_pi_apply {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ}
    (hf : HasDerivAt f f' t) (k : ι) :
    HasDerivAt (fun s => f s k) (f' k) t :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).hasFDerivAt.comp_hasDerivAt t hf

/-! ### Section 1: General analytic, jet, and connection helpers -/

private theorem rtbc_slice_eps {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ × E → F} {x : E} (hf : AnalyticAt ℂ f (0, x)) :
    AnalyticAt ℂ (fun ε => f (ε, x)) 0 :=
  AnalyticAt.comp (g := f) (f := fun ε : ℂ => (ε, x)) hf (analyticAt_id.prod analyticAt_const)

private theorem rtbc_slice_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E × ℂ → F} {x : E} {t : ℂ} (hf : AnalyticAt ℂ f (x, t)) :
    AnalyticAt ℂ (fun s => f (x, s)) t :=
  AnalyticAt.comp (g := f) (f := fun s : ℂ => (x, s)) hf (analyticAt_const.prod analyticAt_id)

private theorem rtbc_jetTrunc_le [BundleCocHyp T_5_ft14_step_jet_calculus_v1] {k M : ℕ} (hkm : k ≤ M) {f g : ℂ → ℂ}
    (h : jetTrunc M f = jetTrunc M g) : jetTrunc k f = jetTrunc k g := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  rw [hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
  intro j hj
  exact h j (hj.trans hkm)

private theorem rtbc_jetTrunc_zero_le [BundleCocHyp T_5_ft14_step_jet_calculus_v1] {k M : ℕ} (hkm : k ≤ M) {f : ℂ → ℂ}
    (h : jetTrunc M f = 0) : jetTrunc k f = 0 := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  rw [hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h ⊢
  intro j hj
  exact h j (hj.trans hkm)

private theorem rtbc_open_star_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {ρ : ℝ} :
    IsOpen {p : E × ℂ | p.2 ∈ ball (0 : ℂ) ρ ∧ ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ W} := by
  rw [isOpen_iff_mem_nhds]
  intro p₀ ⟨hp₀_b, hp₀_W⟩
  let f : (E × ℂ) × ℝ → E × ℂ := fun q => (q.1.1, (q.2 : ℂ) * q.1.2)
  have hf_cont : Continuous f :=
    (continuous_fst.comp continuous_fst).prodMk
      ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_snd.comp continuous_fst))
  have hsub : ({p₀} : Set (E × ℂ)) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ f ⁻¹' W := by
    rintro ⟨p, σ⟩ ⟨hp, hσ⟩
    rw [Set.mem_singleton_iff] at hp; subst hp
    exact hp₀_W σ hσ
  obtain ⟨U, V, hU_open, _, hp₀U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hW.preimage hf_cont) hsub
  have hU_mem : U ∩ (Prod.snd ⁻¹' ball (0 : ℂ) ρ) ∈ 𝓝 p₀ :=
    Filter.inter_mem (hU_open.mem_nhds (hp₀U rfl))
      ((isOpen_ball.preimage continuous_snd).mem_nhds hp₀_b)
  exact Filter.mem_of_superset hU_mem fun p ⟨hpU, hpb⟩ =>
    ⟨hpb, fun σ hσ => hUV (Set.mk_mem_prod hpU (hKV hσ))⟩

/-- A complex-differentiable function with vanishing derivative on an open preconnected set is
constant, proved directly from local ball constancy (`T_5_ft14_step_jet_calculus_v1`). -/
private theorem rtbc_preconnected_const_of_deriv_zero [BundleCocHyp T_5_ft14_step_jet_calculus_v1] {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsPreconnected D) {f : ℂ → ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hdiff : ∀ z ∈ D, DifferentiableAt ℂ f z)
    (hderiv : ∀ z ∈ D, deriv f z = 0) :
    ∀ z ∈ D, f z = f z₀ := by
  let A : Set ℂ := {z | z ∈ D ∧ f z = f z₀}
  let B : Set ℂ := {z | z ∈ D ∧ f z ≠ f z₀}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzD, hfz⟩
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hD_open z hzD
    refine ⟨ρ, hρ, fun w hw => ⟨hsub hw, ?_⟩⟩
    exact (C_5_ft14_step_jet_calculus_v1.2.1.2.2.2.2.1 hρ
      (fun u hu => hdiff u (hsub hu)) (fun u hu => hderiv u (hsub hu)) w hw).trans hfz
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzD, hfz⟩
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hD_open z hzD
    refine ⟨ρ, hρ, fun w hw => ⟨hsub hw, ?_⟩⟩
    rw [C_5_ft14_step_jet_calculus_v1.2.1.2.2.2.2.1 hρ
      (fun u hu => hdiff u (hsub hu)) (fun u hu => hderiv u (hsub hu)) w hw]
    exact hfz
  intro z hz
  by_contra hne
  have hsub : D ⊆ A ∪ B := fun w hw => by
    by_cases h : f w = f z₀
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  obtain ⟨w, -, ⟨-, h1⟩, ⟨-, h2⟩⟩ :=
    hD_conn A B hA_open hB_open hsub ⟨z₀, hz₀, hz₀, rfl⟩ ⟨z, hz, hz, hne⟩
  exact h2 h1

/-- Jet constancy along an open preconnected complex domain `D`. -/
private theorem rtbc_jetTrunc_const_on_open_preconnected [BundleCocHyp T_5_ft14_step_jet_calculus_v1] (M : ℕ) {D : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D) {F : ℂ × ℂ → ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hFA : ∀ z ∈ D, AnalyticAt ℂ F (0, z))
    (hF0 : jetTrunc M (fun ε => F (ε, z₀)) = 0)
    (hFd : ∀ z ∈ D, jetTrunc M (fun ε => deriv (fun s => F (ε, s)) z) = 0) :
    ∀ z ∈ D, jetTrunc M (fun ε => F (ε, z)) = 0 := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  intro z hz
  rw [hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  intro k hk
  have hk0 : ampTaylorCoeff (fun ε => F (ε, z₀)) k = 0 :=
    (hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 M _).1 hF0 k hk
  have hconst := rtbc_preconnected_const_of_deriv_zero hD_open hD_conn hz₀
    (f := fun s => ampTaylorCoeff (fun ε => F (ε, s)) k)
    (fun s hs => (hJC.2.1.2.2.1 (hFA s hs) k).1.differentiableAt)
    (fun s hs => (hJC.2.1.2.2.1 (hFA s hs) k).2.trans
      ((hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 M _).1 (hFd s hs) k hk))
    z hz
  exact hconst.trans hk0

private theorem rtbc_coordPartial_eq_fderiv {f : MPt → ℂ} {x : MPt}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a f x = fderiv ℂ f x (Pi.single a 1) := by
  have hsh : ∀ t : ℂ, shift x a t = x + t • Pi.single a (1 : ℂ) := fun t => by
    funext b; simp [shift, Pi.single_apply]
  unfold coordPartial
  simp_rw [hsh]
  have hds : HasDerivAt (fun t : ℂ => x + t • Pi.single a (1 : ℂ)) (Pi.single a (1 : ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • Pi.single a (1 : ℂ)) := by
    simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hds).deriv

private theorem rtbc_param_coordPartial_analyticAt {F : ℂ × MPt → ℂ} {ε₀ : ℂ} {x₀ : MPt}
    (hF : AnalyticAt ℂ F (ε₀, x₀)) (a : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => coordPartial a (fun y => F (p.1, y)) p.2) (ε₀, x₀) := by
  let ev : (ℂ × MPt →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : MPt))
  have hlin : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ F p ((0 : ℂ), Pi.single a (1 : ℂ))) (ε₀, x₀) :=
    AnalyticAt.comp (g := ev) (f := fderiv ℂ F) (ev.analyticAt _) hF.fderiv
  refine hlin.congr ?_
  filter_upwards [hF.eventually_analyticAt] with p hp
  have hcomp : HasFDerivAt (fun y => F (p.1, y))
      ((fderiv ℂ F p).comp ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ MPt))) p.2 :=
    hp.differentiableAt.hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [rtbc_coordPartial_eq_fderiv hcomp.differentiableAt a, hcomp.fderiv]
  rfl

/-- Joint analyticity of `(ε, (y, v)) ↦ trConnMat (ε * Λ) (g ε) y v l k` on `ℂ × (MPt × MPt)`. -/
private theorem rtbc_trConnMat_joint_analyticAt (Λ : ℂ) (g : ℂ → MetricField)
    {y₀ v₀ : MPt}
    (hgA : ∀ p q : Index, AnalyticAt ℂ (fun u : ℂ × MPt => g u.1 u.2 p q) (0, y₀))
    (hg_det : (g 0 y₀).det ≠ 0) (l k : Fin 6) :
    AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) =>
      trConnMat (p.1 * Λ) (g p.1) p.2.1 p.2.2 l k) (0, (y₀, v₀)) := by
  have hgiA : ∀ p q : Index, AnalyticAt ℂ (fun u : ℂ × MPt => (g u.1 u.2)⁻¹ p q) (0, y₀) :=
    fun p q => AnalyticMatrixInverse.analyticAt_inverse_component (fun u : ℂ × MPt => g u.1 u.2) hgA hg_det p q
  have hmfA : ∀ a b c : Index,
      AnalyticAt ℂ (fun u : ℂ × MPt => metricFirst (g u.1) u.2 a b c) (0, y₀) :=
    fun a b c => rtbc_param_coordPartial_analyticAt (hgA b c) a
  have hconnA : ∀ a b m : Index, AnalyticAt ℂ (fun u : ℂ × MPt =>
      connection (g u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g u.1))
        u.2 a b m) (0, y₀) := by
    intro a b m
    have hrw : (fun u : ℂ × MPt => connection (g u.1)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g u.1)) u.2 a b m) =
        fun u => ∑ c : Index, (g u.1 u.2)⁻¹ m c *
          ((1 / 2 : ℂ) * (metricFirst (g u.1) u.2 a b c + metricFirst (g u.1) u.2 b a c -
            metricFirst (g u.1) u.2 c a b)) := funext fun u => by
      simp [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse,
        CoordinateCurvature.lowerConnection, Matrix.mulVec, dotProduct, div_eq_inv_mul]
    rw [hrw]
    exact Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      (hgiA m c).fun_mul (analyticAt_const.fun_mul
        (((hmfA a b c).fun_add (hmfA b a c)).fun_sub (hmfA c a b)))
  have hproj_x : AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) => (p.1, p.2.1)) (0, (y₀, v₀)) :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hv_comp : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) => p.2.2 a) (0, (y₀, v₀)) :=
    fun a => AnalyticAt.comp (g := fun w : MPt => w a) (f := fun p : ℂ × (MPt × MPt) => p.2.2)
      ((ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).analyticAt v₀) (analyticAt_snd.comp analyticAt_snd)
  have hg_p : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) => g p.1 p.2.1 a b) (0, (y₀, v₀)) :=
    fun a b => AnalyticAt.comp (g := fun u : ℂ × MPt => g u.1 u.2 a b)
      (f := fun p : ℂ × (MPt × MPt) => (p.1, p.2.1)) (hgA a b) hproj_x
  have hmpA : AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) =>
      metricPair (g p.1 p.2.1) p.2.2 (trMu (Pi.single k 1))) (0, (y₀, v₀)) := by
    have hrw : (fun p : ℂ × (MPt × MPt) => metricPair (g p.1 p.2.1) p.2.2 (trMu (Pi.single k 1))) =
        fun p => ∑ a : Index, p.2.2 a * ∑ b : Index, g p.1 p.2.1 a b * trMu (Pi.single k 1) b :=
      funext fun _ => rfl
    rw [hrw]
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (hv_comp a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (hg_p a b).fun_mul analyticAt_const)
  have hchA : ∀ m : Index, AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) =>
      christoffelAction (g p.1) p.2.1 p.2.2 (trMu (Pi.single k 1)) m) (0, (y₀, v₀)) := fun m =>
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((AnalyticAt.comp (g := fun u : ℂ × MPt => connection (g u.1)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g u.1)) u.2 a b m)
          (f := fun p : ℂ × (MPt × MPt) => (p.1, p.2.1)) (hconnA a b m) hproj_x).fun_mul (hv_comp a)).fun_mul
          analyticAt_const
  show AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) =>
    trConn (p.1 * Λ) (g p.1) p.2.1 p.2.2 (Pi.single k 1) l) (0, (y₀, v₀))
  unfold trConn trVec
  fin_cases l
  · exact hmpA.fun_neg
  · exact (hchA (0, 0)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add
        analyticAt_const).fun_mul (hv_comp (0, 0)))
  · exact (hchA (0, 1)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add
        analyticAt_const).fun_mul (hv_comp (0, 1)))
  · exact (hchA (1, 0)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add
        analyticAt_const).fun_mul (hv_comp (1, 0)))
  · exact (hchA (1, 1)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add
        analyticAt_const).fun_mul (hv_comp (1, 1)))
  · exact (((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_neg).fun_mul hmpA

/-- Joint analyticity of `(ε, (y, v)) ↦ christoffelAction (A ε) y v v m`. -/
private theorem rtbc_christoffelAction_joint_analyticAt (A : ℂ → MetricField)
    {y₀ v₀ : MPt}
    (hAA : ∀ p q : Index, AnalyticAt ℂ (fun u : ℂ × MPt => A u.1 u.2 p q) (0, y₀))
    (hAdet : (A 0 y₀).det ≠ 0) (m : Index) :
    AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) =>
      christoffelAction (A p.1) p.2.1 p.2.2 p.2.2 m) (0, (y₀, v₀)) := by
  have hAiA : ∀ p q : Index, AnalyticAt ℂ (fun u : ℂ × MPt => (A u.1 u.2)⁻¹ p q) (0, y₀) :=
    fun p q => AnalyticMatrixInverse.analyticAt_inverse_component (fun u : ℂ × MPt => A u.1 u.2) hAA hAdet p q
  have hmfA : ∀ a b c : Index,
      AnalyticAt ℂ (fun u : ℂ × MPt => metricFirst (A u.1) u.2 a b c) (0, y₀) :=
    fun a b c => rtbc_param_coordPartial_analyticAt (hAA b c) a
  have hconnA : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × MPt =>
      connection (A u.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (A u.1))
        u.2 a b m) (0, y₀) := by
    intro a b
    have hrw : (fun u : ℂ × MPt => connection (A u.1)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (A u.1)) u.2 a b m) =
        fun u => ∑ c : Index, (A u.1 u.2)⁻¹ m c *
          ((1 / 2 : ℂ) * (metricFirst (A u.1) u.2 a b c + metricFirst (A u.1) u.2 b a c -
            metricFirst (A u.1) u.2 c a b)) := funext fun u => by
      simp [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse,
        CoordinateCurvature.lowerConnection, Matrix.mulVec, dotProduct, div_eq_inv_mul]
    rw [hrw]
    exact Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      (hAiA m c).fun_mul (analyticAt_const.fun_mul
        (((hmfA a b c).fun_add (hmfA b a c)).fun_sub (hmfA c a b)))
  have hproj_x : AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) => (p.1, p.2.1)) (0, (y₀, v₀)) :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hv_comp : ∀ a : Index, AnalyticAt ℂ (fun p : ℂ × (MPt × MPt) => p.2.2 a) (0, (y₀, v₀)) :=
    fun a => AnalyticAt.comp (g := fun w : MPt => w a) (f := fun p : ℂ × (MPt × MPt) => p.2.2)
      ((ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).analyticAt v₀) (analyticAt_snd.comp analyticAt_snd)
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      ((AnalyticAt.comp (g := fun u : ℂ × MPt => connection (A u.1)
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (A u.1)) u.2 a b m)
        (f := fun p : ℂ × (MPt × MPt) => (p.1, p.2.1)) (hconnA a b) hproj_x).fun_mul (hv_comp a)).fun_mul (hv_comp b)

private theorem rtbc_trConnMat_smul [BundleCocHyp T_4_2_tractor_linear] (lam c : ℂ) (g : MetricField) (x v : Point) :
    trConnMat lam g x (c • v) = c • trConnMat lam g x v := by
  ext l k
  simp only [trConnMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [(C_4_2_tractor_linear.2.2.2.1 lam g x v 0 (Pi.single k 1) 0 c).2.2.2]
  rfl

private theorem rtbc_christoffelAction_smul (g : MetricField) (x v : Point) (c : ℂ) (m : Index) :
    christoffelAction g x (c • v) (c • v) m = c ^ 2 * christoffelAction g x v v m := by
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem rtbc_christoffelAction_eq_zero_of_const {A : MetricField} {y : MPt}
    {M₀ : Matrix Index Index ℂ} (hA : ∀ᶠ u in 𝓝 y, A u = M₀) (v w : Point) (m : Index) :
    christoffelAction A y v w m = 0 := by
  simp only [christoffelAction]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hmf : ∀ p q r' : Index, metricFirst A y p q r' = 0 := fun p q r' => by
    have hev : (fun u => A u q r') =ᶠ[𝓝 y] fun _ => M₀ q r' :=
      hA.mono fun u hu => congrFun (congrFun hu q) r'
    have hdiff : DifferentiableAt ℂ (fun u => A u q r') y :=
      (differentiableAt_const (M₀ q r')).congr_of_eventuallyEq hev
    change coordPartial p (fun u => A u q r') y = 0
    rw [rtbc_coordPartial_eq_fderiv hdiff p, hev.fderiv_eq (𝕜 := ℂ),
      (hasFDerivAt_const (𝕜 := ℂ) (M₀ q r') y).fderiv]
    rfl
  have hc : connection A (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse A) y a b m = 0 := by
    simp [connection, CoordinateCurvature.lowerConnection, hmf, Matrix.mulVec, dotProduct]
  rw [hc, zero_mul, zero_mul]

/-- Universal ray-time injectivity modulo `ε^(N+2)`. -/
private theorem rtbc_ray_time_inj [BundleCocHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    {s₁ s₂ : ℂ → ℂ} (hs₁A : AnalyticAt ℂ s₁ 0) (hs₂A : AnalyticAt ℂ s₂ 0)
    (hs0_eq : s₁ 0 = s₂ 0) (hs0_in : s₁ 0 ∈ ball (0 : ℂ) ρ₀)
    (hcoord : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (s₁ ε) (p1Other i.2, p1Other i.1)) =
      jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (s₂ ε) (p1Other i.2, p1Other i.1))) :
    jetTrunc (N + 1) s₁ = jetTrunc (N + 1) s₂ := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  let b : Index := (p1Other i.2, p1Other i.1)
  have hsg : ft2Sign i * ft2Sign i = 1 := by unfold ft2Sign; split_ifs <;> norm_num
  have hrayA : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b) (0, s₁ 0) :=
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) (s₁ 0) (by rw [hCan.2.2.1]; exact hs0_in)).1 b
  have hr1A : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (s₁ ε) b) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b)
      (f := fun ε => (ε, s₁ ε)) hrayA (analyticAt_id.prod hs₁A)
  have hr2A : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (s₂ ε) b) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b)
      (f := fun ε => (ε, s₂ ε)) (hs0_eq ▸ hrayA) (analyticAt_id.prod hs₂A)
  let H : ℂ × (Fin 1 → ℂ) → ℂ := fun p =>
    R.lift.rayPoint p.1 i z (p.2 0) b - ft2Sign i * (p.2 0)
  have hHA : AnalyticAt ℂ H (0, fun _ => s₁ 0) :=
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b)
      (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0)) hrayA
      (analyticAt_fst.prod
        (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
          ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _)
          analyticAt_snd))).fun_sub
    (analyticAt_const.fun_mul
      (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
        ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _)
        analyticAt_snd))
  have hH0_const : ∀ᶠ y : Fin 1 → ℂ in 𝓝 (fun _ => s₁ 0), H (0, y) = H (0, fun _ => s₁ 0) := by
    have hev : ∀ᶠ y : Fin 1 → ℂ in 𝓝 (fun _ => s₁ 0), y 0 ∈ ball (0 : ℂ) ρ₀ :=
      ((continuous_apply (0 : Fin 1)).continuousAt.eventually (isOpen_ball.mem_nhds hs0_in))
    refine hev.mono fun y hy => ?_
    have hfl : ∀ t ∈ ball (0 : ℂ) ρ₀, R.lift.rayPoint 0 i z t b = ft2Sign i * t := fun t ht => by
      rw [(hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz ht).1]
      dsimp only [b]
      rcases i with ⟨_ | _, _ | _⟩ <;>
        simp [ft2RayPoint, ft2RayBase, ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other]
    dsimp only [H]
    rw [hfl (y 0) hy, hfl (s₁ 0) hs0_in, sub_self, sub_self]
  have hind : ∀ k : ℕ, k ≤ N + 1 → jetTrunc k s₁ = jetTrunc k s₂ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        iteratedDeriv_zero]
      exact hs0_eq
    | succ m ih =>
      intro hmk
      have hprev : jetTruncVec m (fun ε (_ : Fin 1) => s₁ ε) =
          jetTruncVec m (fun ε (_ : Fin 1) => s₂ ε) := funext fun _ => ih (by omega)
      have hHeq := hJC.2.1.2.2.2.2.2.2.2.2.2.1 m H (fun ε _ => s₁ ε) (fun ε _ => s₂ ε)
        hHA (fun _ => hs₁A) (fun _ => hs₂A) hH0_const hprev
      have hr_m : jetTrunc (m + 1) (fun ε => R.lift.rayPoint ε i z (s₁ ε) b) =
          jetTrunc (m + 1) (fun ε => R.lift.rayPoint ε i z (s₂ ε) b) :=
        rtbc_jetTrunc_le hmk hcoord
      have hsg_s1 : AnalyticAt ℂ (fun ε => ft2Sign i * s₁ ε) 0 := analyticAt_const.fun_mul hs₁A
      have hsg_s2 : AnalyticAt ℂ (fun ε => ft2Sign i * s₂ ε) 0 := analyticAt_const.fun_mul hs₂A
      have hsub1 := hJC.1.2.2.2.2.2.2.2.2.1 (m + 1) hr1A hsg_s1
      have hsub2 := hJC.1.2.2.2.2.2.2.2.2.1 (m + 1) hr2A hsg_s2
      dsimp only [H] at hHeq
      rw [hsub1, hsub2, hr_m] at hHeq
      have hsc : jetTrunc (m + 1) (fun ε => ft2Sign i * s₁ ε) =
          jetTrunc (m + 1) (fun ε => ft2Sign i * s₂ ε) := by
        have h := congrArg (fun x => jetTrunc (m + 1) (fun ε => R.lift.rayPoint ε i z (s₂ ε) b) - x) hHeq
        simpa only [sub_sub_cancel] using h
      rw [hJC.1.2.2.2.2.2.2.1 (m + 1) (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ft2Sign i) 0) hs₁A,
          hJC.1.2.2.2.2.2.2.1 (m + 1) (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ft2Sign i) 0) hs₂A,
          hJC.1.2.2.1] at hsc
      have hmul := congrArg (fun x => algebraMap ℂ (JetAlgebra (m + 1)) (ft2Sign i) * x) hsc
      simp only [← mul_assoc, ← map_mul, hsg, map_one, one_mul] at hmul
      exact hmul
  exact hind (N + 1) le_rfl

private theorem rtbc_flat_hitTime_self [BundleCocHyp T_5_flat_charts_cocycle] (i : K5Chart) (z : P9Pt) :
    ft2HitTime i i z = 0 := by
  have htr : k5Transition i i z = z := (C_5_flat_charts_cocycle.1 i z).2.1
  unfold ft2HitTime ft2RayPoint
  rw [htr, zero_smul, add_zero]
  rcases i with ⟨_ | _, _ | _⟩ <;> simp [ft2RayBase, ft2Coord, p1Hat, p1Other]

private theorem rtbc_flat_hitTime_cocycle [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_6_jet_trunc_residue] [BundleCocHyp T_5_flat_charts_cocycle] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i j l : K5Chart} {z : P9Pt}
    (hij : z ∈ C.overlap i j) (hil : z ∈ C.overlap i l)
    (hjl : k5Transition i j z ∈ C.overlap j l) :
    ft2HitTime i l z =
      ft2HitTime i j z + k5Multiplier i j z * ft2HitTime j l (k5Transition i j z) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hres := hJC.2.2.2.1 C hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  have hland0 : ∀ a b : K5Chart, ∀ w ∈ C.overlap a b,
      ft2RayPoint a w (ft2HitTime a b w) = ft2RayPoint b (k5Transition a b w) 0 := by
    intro a b w hw
    have hw_ch : w ∈ C.chart a := (hGraph.1.2.1 a b).2 hw
    have hτ0 : R.lift.hitTime 0 a b w = ft2HitTime a b w :=
      hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b w hw
    have hτ0_in : ft2HitTime a b w ∈ ball (0 : ℂ) ρ₀ := mem_ball_zero_iff.2 (hfit.2.2 a b w hw)
    have hφ0 : ft4PolyTransition C.point 0 a b w = k5Transition a b w := hres.2 a b w hw
    have hw_ch' : k5Transition a b w ∈ C.chart b := by
      have hres_w : (fun m => residue (N + 1) (C.point a b w m)) = k5Transition a b w := by
        rw [← hφ0]; funext m; exact (hJC.1.1 (N + 1) _).symm
      exact (hGraph.1.2.1 b a).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 a b w hw).1)
    funext idx
    have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 a b w hw).2.2.2.2.1 idx
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at hL
    have hr := congrArg (residue (N + 1)) hL
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hτ0, hφ0] at hr
    rw [← (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hw_ch hτ0_in).1,
        ← (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hw_ch' (mem_ball_self hρ₀)).1]
    exact hr
  have h1 := hland0 i j z hij
  have h2 := hland0 j l (k5Transition i j z) hjl
  have h3 := hland0 i l z hil
  have hcomp : k5Transition j l (k5Transition i j z) = k5Transition i l z :=
    (C_5_flat_charts_cocycle.2.2.1 i j l z (hres.1 i j z hij) (hres.1 j l _ hjl)).2.1
  rw [hcomp] at h2
  have hmul : ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • ft2RayDir i z :=
    hJC.2.2.2.2.2.1 i j z (hres.1 i j z hij)
  have hpt : ft2RayPoint i z (ft2HitTime i l z) =
      ft2RayPoint i z (ft2HitTime i j z +
        k5Multiplier i j z * ft2HitTime j l (k5Transition i j z)) := by
    calc ft2RayPoint i z (ft2HitTime i l z)
        = ft2RayPoint l (k5Transition i l z) 0 := h3
      _ = ft2RayPoint j (k5Transition i j z) (ft2HitTime j l (k5Transition i j z)) := h2.symm
      _ = ft2RayPoint j (k5Transition i j z) 0 +
            ft2HitTime j l (k5Transition i j z) • ft2RayDir j (k5Transition i j z) := by
          simp [ft2RayPoint]
      _ = ft2RayPoint i z (ft2HitTime i j z) +
            ft2HitTime j l (k5Transition i j z) • (k5Multiplier i j z • ft2RayDir i z) := by
          rw [← h1, hmul]
      _ = ft2RayPoint i z (ft2HitTime i j z +
            k5Multiplier i j z * ft2HitTime j l (k5Transition i j z)) := by
          simp only [ft2RayPoint, smul_smul, add_assoc, ← add_smul, mul_comm]
  have hcoord := congrFun hpt (p1Other i.2, p1Other i.1)
  have hval : ∀ t : ℂ, ft2RayPoint i z t (p1Other i.2, p1Other i.1) = ft2Sign i * t := fun t => by
    rcases i with ⟨_ | _, _ | _⟩ <;>
      simp [ft2RayPoint, ft2RayBase, ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other]
  rw [hval, hval] at hcoord
  have hsg : ft2Sign i ≠ 0 := by unfold ft2Sign; split_ifs <;> norm_num
  exact mul_left_cancel₀ hsg hcoord

/-! ### Section 2: Joint holomorphicity of Taylor coefficients `xk` and `τk` -/

private theorem rtbc_hitTime_flat_analytic [BundleCocHyp T_5_1_flat_transition_analytic_at] (i j : K5Chart) {z : P9Pt} (hz : z ∈ k5Overlap i j) :
    AnalyticAt ℂ (fun w : P9Pt => ft2HitTime i j w) z := by
  have hop : IsOpen (k5Overlap i j) := by
    have part (p : Prop) (v : Fin 5) : IsOpen {w : P9Pt | p → w v ≠ 0} := by
      by_cases h : p
      · simpa only [h, true_implies] using
          (isOpen_ne_fun (continuous_apply v) continuous_const : IsOpen {w : P9Pt | w v ≠ 0})
      · simp [h]
    exact (part (i.1 ≠ j.1) 4).inter (part (i.2 ≠ j.2) 2)
  have htr : AnalyticAt ℂ (k5Transition i j) z :=
    C_5_1_flat_transition_analytic_at i j hop subset_rfl z hz
  have hcoord : ∀ {a b c d : P9Pt → ℂ} {w : P9Pt},
      AnalyticAt ℂ a w → AnalyticAt ℂ b w → AnalyticAt ℂ c w → AnalyticAt ℂ d w →
      ∀ u : Index, AnalyticAt ℂ (fun v => ft2Coord j (a v) (b v) (c v) (d v) u) w := by
    intro a b c d w ha hb hc hd u
    unfold ft2Coord; split_ifs <;> assumption
  have hbase : AnalyticAt ℂ (fun w : P9Pt => ft2RayBase j w (p1Other i.2, p1Other i.1))
      (k5Transition i j z) := by
    have hp : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) (k5Transition i j z) := fun m =>
      (ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt _
    unfold ft2RayBase
    exact hcoord ((hp 0).fun_add ((hp 4).fun_mul (hp 3))) (hp 1) (hp 3).fun_neg analyticAt_const _
  have heq : (fun w : P9Pt => ft2HitTime i j w) =
      fun w => ft2Sign i * ft2RayBase j (k5Transition i j w) (p1Other i.2, p1Other i.1) := by
    funext w; unfold ft2HitTime ft2RayPoint; simp only [zero_smul, add_zero]
  rw [heq]
  exact analyticAt_const.fun_mul (AnalyticAt.comp (g := fun w : P9Pt =>
    ft2RayBase j w (p1Other i.2, p1Other i.1)) (f := k5Transition i j) hbase htr)

private theorem rtbc_flat_rayPoint_analytic (i : K5Chart) (a : Index) :
    AnalyticOnNhd ℂ (fun p : P9Pt × ℂ => ft2RayPoint i p.1 p.2 a) Set.univ := by
  intro p _
  have hcoord : ∀ {u1 u2 u3 u4 : P9Pt × ℂ → ℂ},
      AnalyticAt ℂ u1 p → AnalyticAt ℂ u2 p → AnalyticAt ℂ u3 p → AnalyticAt ℂ u4 p →
      AnalyticAt ℂ (fun v => ft2Coord i (u1 v) (u2 v) (u3 v) (u4 v) a) p := by
    intro u1 u2 u3 u4 h1 h2 h3 h4
    unfold ft2Coord; split_ifs <;> assumption
  have hz : ∀ m : Fin 5, AnalyticAt ℂ (fun v : P9Pt × ℂ => v.1 m) p := fun m =>
    AnalyticAt.comp (g := fun w : P9Pt => w m) (f := Prod.fst)
      ((ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt p.1) analyticAt_fst
  have hb : AnalyticAt ℂ (fun v : P9Pt × ℂ => ft2RayBase i v.1 a) p := by
    unfold ft2RayBase
    exact hcoord ((hz 0).fun_add ((hz 4).fun_mul (hz 3))) (hz 1) (hz 3).fun_neg analyticAt_const
  have hd : AnalyticAt ℂ (fun v : P9Pt × ℂ => ft2RayDir i v.1 a) p := by
    have e : (fun v : P9Pt × ℂ => ft2RayDir i v.1 a) =
        fun v => ft2Sign i * ft2Coord i (v.1 2 * v.1 4) (-v.1 4) (-v.1 2) 1 a := funext fun _ => by
      simp [ft2RayDir]
    rw [e]
    exact analyticAt_const.fun_mul
      (hcoord ((hz 2).fun_mul (hz 4)) (hz 4).fun_neg (hz 2).fun_neg analyticAt_const)
  have e : (fun v : P9Pt × ℂ => ft2RayPoint i v.1 v.2 a) =
      fun v => ft2RayBase i v.1 a + v.2 * ft2RayDir i v.1 a := funext fun _ => by
    simp [ft2RayPoint]
  rw [e]
  exact hb.fun_add (analyticAt_snd.fun_mul hd)

private theorem rtbc_ray_hit_holo [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R) :
    (∀ i : K5Chart, ∀ k : ℕ, k ≤ N + 1 → ∀ a : Index,
      AnalyticOnNhd ℂ (fun p : P9Pt × ℂ => ampTaylorCoeff (fun ε => R.lift.rayPoint ε i p.1 p.2 a) k)
        (C.chart i ×ˢ ball (0 : ℂ) ρ₀)) ∧
    (∀ i j : K5Chart, ∀ k : ℕ, k ≤ N + 1 →
      AnalyticOnNhd ℂ (fun z : P9Pt => ampTaylorCoeff (fun ε => R.lift.hitTime ε i j z) k)
        (C.overlap i j)) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hchart_open : ∀ i : K5Chart, IsOpen (C.chart i) := fun i => by
    rw [← (hGraph.1.2.2.1 i).1]
    exact (hGraph.1.2.1 i i).1
  have hres_pt := hJC.2.2.2.1 C hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  let xk : K5Chart → ℕ → P9Pt → ℂ → MPt := fun i k z t a =>
    ampTaylorCoeff (fun ε => R.lift.rayPoint ε i z t a) k
  let τk : K5Chart → K5Chart → ℕ → P9Pt → ℂ := fun i j k z =>
    ampTaylorCoeff (fun ε => R.lift.hitTime ε i j z) k
  have hxk_holo : ∀ i : K5Chart, ∀ k : ℕ, k ≤ N + 1 → ∀ a : Index,
      AnalyticOnNhd ℂ (fun p : P9Pt × ℂ => xk i k p.1 p.2 a) (C.chart i ×ˢ ball (0 : ℂ) ρ₀) := by
    intro i k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero =>
        intro a p hp
        refine (rtbc_flat_rayPoint_analytic i a p (Set.mem_univ p)).congr ?_
        refine Filter.eventually_of_mem ((hchart_open i).prod isOpen_ball |>.mem_nhds hp) fun q hq => ?_
        have hfl := (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hq.1 hq.2).1
        show ft2RayPoint i q.1 q.2 a = ampTaylorCoeff (fun ε => R.lift.rayPoint ε i q.1 q.2 a) 0
        simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
          iteratedDeriv_zero]
        exact (congrFun hfl a).symm
      | succ m =>
        have hprev_holo : ∀ j < m + 1, ∀ b : Index,
            AnalyticOnNhd ℂ (fun p : P9Pt × ℂ => xk i j p.1 p.2 b)
              (C.chart i ×ˢ ball (0 : ℂ) ρ₀) := fun j hj b => ih j hj (by omega) b
        let V : ℂ × (P9Pt × MPt) → MPt := fun p a =>
          ∑ b : Index, (R.lift.auxMetric p.1 p.2.2)⁻¹ a b *
            fderiv ℂ (fun y' => R.lift.graph p.1 i y' ![p.2.1 2, p.2.1 4]) p.2.2 (Pi.single b 1)
        have hVA : ∀ z ∈ C.chart i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ a : Index,
            AnalyticAt ℂ (fun p : ℂ × (P9Pt × MPt) => V p a) (0, (z, y)) := by
          intro z hz y hy a
          have hq_in : ‖(![z 2, z 4] : K5Dir)‖ < r_dir :=
            (pi_norm_lt_iff (by linarith [hGraph.2.2.2.1])).2 fun q => by
              fin_cases q
              · exact (hfit.2.1 i z hz).1
              · exact (hfit.2.1 i z hz).2.1
          have hG3 : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2)
              (0, y, ![z 2, z 4]) :=
            hCan.2.2.2.2.2.2.2.2.2.2.1.1 i y (by rw [hCan.1]; exact hy) ![z 2, z 4]
              (by rw [hCan.2.1]; exact hq_in)
          have hAA : ∀ p q : Index,
              AnalyticAt ℂ (fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 p q) (0, y) := fun p q =>
            hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 y (by rw [hCan.1]; exact hy) p q
          have hAdet : (R.lift.auxMetric 0 y).det ≠ 0 :=
            (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 y (by rw [hCan.1]; exact hy)).1
          have hAinv : ∀ b : Index, AnalyticAt ℂ
              (fun p : ℂ × (P9Pt × MPt) => (R.lift.auxMetric p.1 p.2.2)⁻¹ a b) (0, (z, y)) :=
            fun b => AnalyticAt.comp (g := fun u : ℂ × MPt => (R.lift.auxMetric u.1 u.2)⁻¹ a b)
              (f := fun p : ℂ × (P9Pt × MPt) => (p.1, p.2.2))
              (AnalyticMatrixInverse.analyticAt_inverse_component
                (fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2) hAA hAdet a b)
              (analyticAt_fst.prod (analyticAt_snd.comp analyticAt_snd))
          have hGfd : ∀ b : Index, AnalyticAt ℂ
              (fun p : ℂ × (P9Pt × MPt) =>
                fderiv ℂ (fun y' => R.lift.graph p.1 i y' ![p.2.1 2, p.2.1 4]) p.2.2
                  (Pi.single b 1)) (0, (z, y)) := fun b => by
            let map3 : ℂ × (P9Pt × MPt) → ℂ × MPt × K5Dir :=
              fun p => (p.1, p.2.2, ![p.2.1 2, p.2.1 4])
            have hmap3 : AnalyticAt ℂ map3 (0, (z, y)) := by
              have hq : AnalyticAt ℂ (fun p : ℂ × (P9Pt × MPt) => (![p.2.1 2, p.2.1 4] : K5Dir))
                  (0, (z, y)) := AnalyticAt.pi fun q => by
                fin_cases q
                · exact AnalyticAt.comp (g := fun w : P9Pt => w 2)
                    (f := fun p : ℂ × (P9Pt × MPt) => p.2.1)
                    ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z)
                    (analyticAt_fst.comp analyticAt_snd)
                · exact AnalyticAt.comp (g := fun w : P9Pt => w 4)
                    (f := fun p : ℂ × (P9Pt × MPt) => p.2.1)
                    ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt z)
                    (analyticAt_fst.comp analyticAt_snd)
              exact analyticAt_fst.prod ((analyticAt_snd.comp analyticAt_snd).prod hq)
            let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
              ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))
            have hlin : AnalyticAt ℂ (fun p : ℂ × (P9Pt × MPt) =>
                fderiv ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2) (map3 p)
                  ((0 : ℂ), (Pi.single b 1, (0 : K5Dir)))) (0, (z, y)) :=
              AnalyticAt.comp (g := fun v => ev (fderiv ℂ (fun w : ℂ × MPt × K5Dir => R.lift.graph w.1 i w.2.1 w.2.2) v))
                (f := map3) (AnalyticAt.comp (g := ev) (f := fderiv ℂ _) (ev.analyticAt _) hG3.fderiv) hmap3
            refine hlin.congr ?_
            exact (hmap3.continuousAt.eventually hG3.eventually_analyticAt).mono fun p hp => by
              have hcomp := hp.differentiableAt.hasFDerivAt.comp p.2.2
                ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2.2).prodMk
                  ((hasFDerivAt_id p.2.2).prodMk (hasFDerivAt_const (𝕜 := ℂ) ![p.2.1 2, p.2.1 4] p.2.2)))
              have hfd_eq : fderiv ℂ (fun y' => R.lift.graph p.1 i y' ![p.2.1 2, p.2.1 4]) p.2.2 = _ :=
                hcomp.fderiv
              dsimp only [ev]; rw [hfd_eq]; rfl
          exact Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAinv b).fun_mul (hGfd b)
        have hV0_const : ∀ z ∈ C.chart i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ a : Index,
            V (0, (z, y)) a = ft2RayDir i z a := by
          intro z _ y hy a
          have haux0 := hJC.2.2.2.2.2.2.1 C d B R hGraph hCan hy
          have hG0 : (fun y' => R.lift.graph 0 i y' ![z 2, z 4]) =ᶠ[𝓝 y]
              fun y' => ft2FlatScalar i y' ![z 2, z 4] :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun u hu => by
              rw [hCan.2.2.2.1]
              show jetLift (N + 1) (C.graph i u ![z 2, z 4]) 0 = ft2FlatScalar i u ![z 2, z 4]
              rw [hJC.1.1]
              exact hGraph.2.2.2.2.2.2.2.1 i u hu ![z 2, z 4]
          have hclm : (fun u => ft2FlatScalar i u ![z 2, z 4]) = ⇑(ft2ScalarCLM i ![z 2, z 4]) :=
            funext fun u => by simp [ft2ScalarCLM, ft2FlatScalar]
          dsimp only [V]
          rw [haux0, Matrix.inv_eq_right_inv FixedTangent.metric_mul_self, hG0.fderiv_eq (𝕜 := ℂ),
            hclm, ContinuousLinearMap.fderiv]
          have hfd_b : ∀ b : Index, ft2ScalarCLM i ![z 2, z 4] (Pi.single b 1) =
              FixedTangent.metric.mulVec (ft2RayDir i z) b := fun b => by
            have h1 : ft2ScalarCLM i ![z 2, z 4] (Pi.single b 1) =
                ft2FlatScalar i (Pi.single b 1) ![z 2, z 4] := by simp [ft2ScalarCLM, ft2FlatScalar]
            rw [h1]
            have h2 : metricPair FixedTangent.metric (ft2RayDir i z) (Pi.single b 1) =
                ft2FlatScalar i (Pi.single b 1) ![z 2, z 4] := by
              rcases i with ⟨_ | _, _ | _⟩ <;>
                simp [metricPair, ft2RayDir, ft2Coord, ft2Sign, ft2FlatScalar, dotProduct,
                  Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric,
                  epsilonLower, p1Hat, p1Other] <;> ring
            rw [← h2]
            simp only [metricPair, dotProduct, Matrix.mulVec]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single b]
            · simp only [Pi.single_eq_same, FixedTangent.metric_symmetric c b, mul_comm, one_mul]
            · intro e _ heb; simp [Pi.single_eq_of_ne heb]
            · intro hm; exact absurd (Finset.mem_univ b) hm
          simp_rw [hfd_b]
          have hmv : (∑ b : Index, FixedTangent.metric a b *
              FixedTangent.metric.mulVec (ft2RayDir i z) b) =
              (FixedTangent.metric * FixedTangent.metric).mulVec (ft2RayDir i z) a := by
            rw [← Matrix.mulVec_mulVec]; rfl
          rw [hmv, FixedTangent.metric_mul_self, Matrix.one_mulVec]
        let Xprev : ℂ → P9Pt → ℂ → MPt := fun ε z t b =>
          ∑ j ∈ Finset.range (m + 1), xk i j z t b * ε ^ j
        let hRHS : Index → P9Pt × ℂ → ℂ := fun a p =>
          ampTaylorCoeff (fun ε => V (ε, (p.1, Xprev ε p.1 p.2)) a) (m + 1)
        have hRHS_holo : ∀ a : Index,
            AnalyticOnNhd ℂ (hRHS a) (C.chart i ×ˢ ball (0 : ℂ) ρ₀) := by
          intro a ⟨z₀, t₀⟩ ⟨hz₀, ht₀⟩
          have hXprevA : AnalyticAt ℂ (fun q : ℂ × (P9Pt × ℂ) => Xprev q.1 q.2.1 q.2.2)
              (0, (z₀, t₀)) := AnalyticAt.pi fun b =>
            Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun j hj =>
              (AnalyticAt.comp (g := fun p : P9Pt × ℂ => xk i j p.1 p.2 b) (f := Prod.snd)
                (hprev_holo j (Finset.mem_range.1 hj) b (z₀, t₀) ⟨hz₀, ht₀⟩) analyticAt_snd).fun_mul
                (analyticAt_fst.pow j)
          have hXprev0 : Xprev 0 z₀ t₀ = ft2RayPoint i z₀ t₀ := by
            funext b
            dsimp only [Xprev]
            rw [Finset.sum_range_succ']
            have hrest : ∑ j ∈ Finset.range m, xk i (j + 1) z₀ t₀ b * (0 : ℂ) ^ (j + 1) = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero j), mul_zero]
            rw [hrest, zero_add, pow_zero, mul_one]
            show ampTaylorCoeff (fun ε => R.lift.rayPoint ε i z₀ t₀ b) 0 = _
            simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
              iteratedDeriv_zero]
            exact congrFun (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz₀ ht₀).1 b
          have hcompA : AnalyticAt ℂ (fun q : ℂ × (P9Pt × ℂ) =>
              V (q.1, (q.2.1, Xprev q.1 q.2.1 q.2.2)) a) (0, (z₀, t₀)) := by
            have hy0 : Xprev 0 z₀ t₀ ∈ ball (0 : MPt) r_pt := by
              rw [hXprev0]; exact hJC.2.2.2.2.2.2.2.1 hfit hz₀ ht₀
            exact AnalyticAt.comp (g := fun p : ℂ × (P9Pt × MPt) => V p a)
              (f := fun q : ℂ × (P9Pt × ℂ) => (q.1, (q.2.1, Xprev q.1 q.2.1 q.2.2)))
              (hVA z₀ hz₀ _ hy0 a)
              (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod hXprevA))
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hcompA.eventually_analyticAt
          have hAon : AnalyticOnNhd ℂ (fun q : ℂ × (P9Pt × ℂ) =>
              V (q.1, (q.2.1, Xprev q.1 q.2.1 q.2.2)) a) (ball (0 : ℂ) δ ×ˢ ball (z₀, t₀) δ) :=
            fun q hq => hball (by rw [← ball_prod_same]; exact hq)
          exact (C_6_amp_coeff_spatial_deriv (P9Pt × ℂ) (ball (z₀, t₀) δ) δ _ isOpen_ball hδ hAon).1
            (m + 1) (z₀, t₀) (mem_ball_self hδ)
        have hx0_holo : ∀ a : Index,
            AnalyticOnNhd ℂ (fun z : P9Pt => xk i (m + 1) z 0 a) (C.chart i) := by
          intro a z₀ hz₀
          have hB := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 i z₀ (Or.inl (Or.inl hz₀))).1 a
          have hB2 : AnalyticAt ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 i p.2 0 a) (0, z₀) :=
            AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 a)
              (f := fun p : ℂ × P9Pt => (p.1, p.2, (0 : ℂ))) hB
              (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hB2.eventually_analyticAt
          have hAon : AnalyticOnNhd ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 i p.2 0 a)
              (ball (0 : ℂ) δ ×ˢ ball z₀ δ) :=
            fun p hp => hball (by rw [← ball_prod_same]; exact hp)
          exact (C_6_amp_coeff_spatial_deriv P9Pt (ball z₀ δ) δ _ isOpen_ball hδ hAon).1
            (m + 1) z₀ (mem_ball_self hδ)
        intro a
        refine hJC.2.1.2.2.2.2.2.2.2.2.2.2.2 (f := fun z t => xk i (m + 1) z t a) (hchart_open i) hρ₀
          (hx0_holo a) (hRHS_holo a) (fun _ _ => rfl) fun z hz t ht => ?_
        have hxA_t : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (0, t) :=
          (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t (by rw [hCan.2.2.1]; exact ht)).1 a
        obtain ⟨hAk, hder_eq⟩ := hJC.2.1.2.2.1 hxA_t (m + 1)
        have hder_val : deriv (fun s => xk i (m + 1) z s a) t = hRHS a (z, t) := by
          rw [hder_eq]
          have hz_ov : z ∈ C.overlap i i := by rw [(hGraph.1.2.2.1 i).1]; exact hz
          have hxt_in : R.lift.rayPoint 0 i z t ∈ ball (0 : MPt) r_pt :=
            (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz ht).2
          have hxp_eps : ∀ b : Index, AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z t b) 0 := fun b =>
            rtbc_slice_eps ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
              (by rw [hCan.2.2.1]; exact ht)).1 b)
          have hdeq_coord : ∀ b : Index, (fun ε => deriv (fun s => R.lift.rayPoint ε i z s b) t) =ᶠ[𝓝 (0 : ℂ)]
              fun ε => deriv (R.lift.rayPoint ε i z) t b := fun b => by
            have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun u => R.lift.rayPoint ε i z u c) t := by
              rw [Filter.eventually_all]; intro c
              have hxc := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
                (by rw [hCan.2.2.1]; exact ht)).1 c
              exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
                hxc.eventually_analyticAt).mono fun ε hε => rtbc_slice_snd hε
            exact hev.mono fun ε hε =>
              (congrFun (hJC.2.1.1 fun c => (hε c).differentiableAt.hasDerivAt).deriv b).symm
          have hxd_eps : ∀ b : Index, AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) t b) 0 := fun b =>
            (rtbc_slice_eps (hJC.2.1.2.1 ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t
              (by rw [hCan.2.2.1]; exact ht)).1 b))).congr (hdeq_coord b)
          have hAx_eps : ∀ p q : Index,
              AnalyticAt ℂ (fun ε => R.lift.auxMetric ε (R.lift.rayPoint ε i z t) p q) 0 := fun p q =>
            AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 p q)
              (f := fun ε => (ε, R.lift.rayPoint ε i z t))
              (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hxt_in) p q)
              (analyticAt_id.prod (AnalyticAt.pi hxp_eps))
          have hAdet : (R.lift.auxMetric 0 (R.lift.rayPoint 0 i z t)).det ≠ 0 :=
            (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hxt_in)).1
          have hAix_eps : ∀ p q : Index,
              AnalyticAt ℂ (fun ε => (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ p q) 0 :=
            fun p q => AnalyticMatrixInverse.analyticAt_inverse_component
              (fun ε => R.lift.auxMetric ε (R.lift.rayPoint ε i z t)) hAx_eps hAdet p q
          have hfd_eps : ∀ b : Index, AnalyticAt ℂ (fun ε =>
              fderiv ℂ (fun y' => R.lift.graph ε i y' ![z 2, z 4]) (R.lift.rayPoint ε i z t)
                (Pi.single b 1)) 0 := fun b => by
            have hq_in : ‖(![z 2, z 4] : K5Dir)‖ < r_dir :=
              (pi_norm_lt_iff (by linarith [hGraph.2.2.2.1])).2 fun q => by
                fin_cases q
                · exact (hfit.2.1 i z hz).1
                · exact (hfit.2.1 i z hz).2.1
            have hG3 := hCan.2.2.2.2.2.2.2.2.2.2.1.1 i (R.lift.rayPoint 0 i z t)
              (by rw [hCan.1]; exact hxt_in) ![z 2, z 4] (by rw [hCan.2.1]; exact hq_in)
            have hmap : AnalyticAt ℂ (fun ε : ℂ => (ε, R.lift.rayPoint ε i z t, (![z 2, z 4] : K5Dir))) 0 :=
              analyticAt_id.prod ((AnalyticAt.pi hxp_eps).prod analyticAt_const)
            let ev : (ℂ × MPt × K5Dir →L[ℂ] ℂ) →L[ℂ] ℂ :=
              ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), ((Pi.single b (1 : ℂ) : MPt), (0 : K5Dir)))
            have hlin : AnalyticAt ℂ (fun ε => fderiv ℂ (fun v : ℂ × MPt × K5Dir =>
                R.lift.graph v.1 i v.2.1 v.2.2) (ε, R.lift.rayPoint ε i z t, ![z 2, z 4])
                ((0 : ℂ), (Pi.single b 1, (0 : K5Dir)))) 0 :=
              AnalyticAt.comp (g := fun v => ev (fderiv ℂ (fun w : ℂ × MPt × K5Dir => R.lift.graph w.1 i w.2.1 w.2.2) v))
                (f := fun ε : ℂ => (ε, R.lift.rayPoint ε i z t, (![z 2, z 4] : K5Dir)))
                (AnalyticAt.comp (g := ev) (f := fderiv ℂ _) (ev.analyticAt _) hG3.fderiv) hmap
            refine hlin.congr ?_
            exact (hmap.continuousAt.eventually hG3.eventually_analyticAt).mono fun ε hε => by
              have hcomp := hε.differentiableAt.hasFDerivAt.comp (R.lift.rayPoint ε i z t)
                ((hasFDerivAt_const (𝕜 := ℂ) ε (R.lift.rayPoint ε i z t)).prodMk
                  ((hasFDerivAt_id (R.lift.rayPoint ε i z t)).prodMk
                    (hasFDerivAt_const (𝕜 := ℂ) (![z 2, z 4] : K5Dir) (R.lift.rayPoint ε i z t))))
              have hfd_eq : fderiv ℂ (fun y' => R.lift.graph ε i y' ![z 2, z 4])
                  (R.lift.rayPoint ε i z t) = _ := hcomp.fderiv
              dsimp only [ev]; rw [hfd_eq]; rfl
          have hvel_eq : jetTrunc (N + 1) (fun ε => deriv (fun s => R.lift.rayPoint ε i z s a) t) =
              jetTrunc (N + 1) (fun ε => V (ε, (z, R.lift.rayPoint ε i z t)) a) := by
            rw [hJC.1.2.1 (N + 1) (hdeq_coord a)]
            have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (R.lift.auxMetric ε (R.lift.rayPoint ε i z t)).det ≠ 0 :=
              (AnalyticMatrixInverse.analyticAt_det _ hAx_eps).continuousAt.eventually_ne hAdet
            have h1 : (fun ε => deriv (R.lift.rayPoint ε i z) t a) =ᶠ[𝓝 (0 : ℂ)]
                fun ε => ∑ b : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                  metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                    (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1) :=
              hdet_ev.mono fun ε hε => by
                have hmp : ∀ b : Index, metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                    (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1) =
                    ∑ c : Index, R.lift.auxMetric ε (R.lift.rayPoint ε i z t) b c *
                      deriv (R.lift.rayPoint ε i z) t c := fun b => by
                  simp only [metricPair, dotProduct, Matrix.mulVec]
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.sum_eq_single b]
                  · simp only [Pi.single_eq_same, mul_one]
                    rw [hCan.2.2.2.2.2.1, hJC.2.2.1 _ ε _ c b, mul_comm]
                  · intro e _ heb; simp [Pi.single_eq_of_ne heb]
                  · intro hm; exact absurd (Finset.mem_univ b) hm
                simp_rw [hmp]
                calc deriv (R.lift.rayPoint ε i z) t a
                    = ∑ c : Index, (if a = c then (1 : ℂ) else 0) * deriv (R.lift.rayPoint ε i z) t c := by simp
                  _ = ∑ c : Index, (∑ b : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                        R.lift.auxMetric ε (R.lift.rayPoint ε i z t) b c) *
                        deriv (R.lift.rayPoint ε i z) t c := by
                        refine Finset.sum_congr rfl fun c _ => ?_
                        have hm : (∑ b : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                            R.lift.auxMetric ε (R.lift.rayPoint ε i z t) b c) =
                            ((R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ *
                              R.lift.auxMetric ε (R.lift.rayPoint ε i z t)) a c := rfl
                        rw [hm, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hε), Matrix.one_apply]
                  _ = _ := by
                        simp_rw [Finset.sum_mul, Finset.mul_sum]
                        rw [Finset.sum_comm]
                        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
            have hmpA : ∀ b : Index, AnalyticAt ℂ (fun ε =>
                metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                  (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1)) 0 := fun b => by
              have e : (fun ε => metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                  (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1)) =
                  fun ε => ∑ c : Index, deriv (R.lift.rayPoint ε i z) t c *
                    R.lift.auxMetric ε (R.lift.rayPoint ε i z t) c b := funext fun ε => by
                simp only [metricPair, dotProduct, Matrix.mulVec]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_eq_single b]
                · simp
                · intro e _ heb; simp [Pi.single_eq_of_ne heb]
                · intro hm; exact absurd (Finset.mem_univ b) hm
              rw [e]
              exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hxd_eps c).fun_mul (hAx_eps c b)
            rw [hJC.1.2.1 (N + 1) h1,
              hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun b _ => (hAix_eps a b).fun_mul (hmpA b)]
            show ∑ b : Index, jetTrunc (N + 1) (fun ε => (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                metricPair (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))
                  (deriv (R.lift.rayPoint ε i z) t) (Pi.single b 1)) =
              jetTrunc (N + 1) (fun ε => ∑ b : Index, (R.lift.auxMetric ε (R.lift.rayPoint ε i z t))⁻¹ a b *
                fderiv ℂ (fun y' => R.lift.graph ε i y' ![z 2, z 4]) (R.lift.rayPoint ε i z t)
                  (Pi.single b 1))
            rw [hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun b _ => (hAix_eps a b).fun_mul (hfd_eps b)]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hAix_eps a b) (hmpA b),
              hJC.1.2.2.2.2.2.2.1 (N + 1) (hAix_eps a b) (hfd_eps b)]
            have hv := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i i z hz_ov).2.2.2.1 t
              (by rw [hCan.2.2.1]; exact ht) (Pi.single b 1)
            rw [hCan.2.2.2.2.2.2.2.2.1] at hv
            rw [hv]
          have hV_const_z : ∀ᶠ y in 𝓝 (R.lift.rayPoint 0 i z t),
              V (0, (z, y)) a = V (0, (z, R.lift.rayPoint 0 i z t)) a :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hxt_in) fun y hy => by
              rw [hV0_const z hz y hy a, hV0_const z hz _ hxt_in a]
          have hXprev_eps : ∀ b : Index, AnalyticAt ℂ (fun ε => Xprev ε z t b) 0 := fun b =>
            Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun j _ =>
              analyticAt_const.fun_mul (analyticAt_id.pow j)
          have hjet_m : jetTruncVec m (fun ε => R.lift.rayPoint ε i z t) =
              jetTruncVec m (fun ε => Xprev ε z t) := funext fun b =>
            (hJC.2.1.2.2.2.2.2.2.2.2.2.2.1 m (fun ε => R.lift.rayPoint ε i z t b)).symm
          have hVz_A : AnalyticAt ℂ (fun q : ℂ × MPt => V (q.1, (z, q.2)) a)
              (0, R.lift.rayPoint 0 i z t) :=
            AnalyticAt.comp (g := fun p : ℂ × (P9Pt × MPt) => V p a)
              (f := fun q : ℂ × MPt => (q.1, (z, q.2)))
              (hVA z hz _ hxt_in a) (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
          have hV_eq := hJC.2.1.2.2.2.2.2.2.2.2.2.1 m
            (fun q : ℂ × MPt => V (q.1, (z, q.2)) a) (fun ε => R.lift.rayPoint ε i z t)
            (fun ε => Xprev ε z t) hVz_A hxp_eps hXprev_eps hV_const_z hjet_m
          have hc1 := (hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 hvel_eq (m + 1) hk
          have hc2 := (hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m + 1) _ _).1 hV_eq (m + 1) le_rfl
          exact hc1.trans hc2
        rw [← hder_val]
        exact hAk.differentiableAt.hasDerivAt
  have hτk_holo : ∀ i j : K5Chart, ∀ k : ℕ, k ≤ N + 1 →
      AnalyticOnNhd ℂ (τk i j k) (C.overlap i j) := by
    intro i j k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero =>
        intro z₀ hz₀
        refine (rtbc_hitTime_flat_analytic i j (hres_pt.1 i j z₀ hz₀)).congr ?_
        refine Filter.eventually_of_mem ((hGraph.1.2.1 i j).1.mem_nhds hz₀) fun z hz => ?_
        show ft2HitTime i j z = ampTaylorCoeff (fun ε => R.lift.hitTime ε i j z) 0
        simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
          iteratedDeriv_zero]
        exact (hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz).symm
      | succ m =>
        let b : Index := (p1Other i.2, p1Other i.1)
        let Xtail : ℂ × (P9Pt × ℂ) → ℂ := fun p =>
          ∑ l ∈ Finset.range (N + 1), p.1 ^ (l + 1) * xk i (l + 1) p.2.1 p.2.2 b
        let τprev : ℂ → P9Pt → ℂ := fun ε z =>
          ∑ l ∈ Finset.range (m + 1), τk i j l z * ε ^ l
        have hprev_τ : ∀ l < m + 1, AnalyticOnNhd ℂ (τk i j l) (C.overlap i j) :=
          fun l hl => ih l hl (by omega)
        let RHS : ℂ × P9Pt → ℂ := fun p =>
          R.lift.rayPoint p.1 j (ft4PolyTransition C.point p.1 i j p.2) 0 b
        have hRHS_ana : ∀ z ∈ C.overlap i j, AnalyticAt ℂ RHS (0, z) := by
          intro z hz
          have hφA : AnalyticAt ℂ (fun p : ℂ × P9Pt => ft4PolyTransition C.point p.1 i j p.2) (0, z) :=
            AnalyticAt.pi fun q => by
              have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hz q
              rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact hpt.1
          have hw_base : ft4PolyTransition C.point 0 i j z ∈ readoutRayBase C R j := by
            right; rw [Set.mem_iUnion]; refine ⟨i, z, hz, ?_⟩
            simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
          have hB := (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 b
          exact AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2 b)
            (f := fun p : ℂ × P9Pt => (p.1, ft4PolyTransition C.point p.1 i j p.2, (0 : ℂ)))
            hB (analyticAt_fst.prod (hφA.prod analyticAt_const))
        let rhs_coeff : P9Pt → ℂ := fun z => ampTaylorCoeff (fun ε => RHS (ε, z)) (m + 1)
        let tail_coeff : P9Pt → ℂ := fun z => ampTaylorCoeff (fun ε => Xtail (ε, (z, τprev ε z))) (m + 1)
        have hrhs_holo : AnalyticOnNhd ℂ rhs_coeff (C.overlap i j) := by
          intro z₀ hz₀
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hRHS_ana z₀ hz₀).eventually_analyticAt
          have hAon : AnalyticOnNhd ℂ RHS (ball (0 : ℂ) δ ×ˢ ball z₀ δ) :=
            fun p hp => hball (by rw [← ball_prod_same]; exact hp)
          exact (C_6_amp_coeff_spatial_deriv P9Pt (ball z₀ δ) δ RHS isOpen_ball hδ hAon).1
            (m + 1) z₀ (mem_ball_self hδ)
        have htail_holo : AnalyticOnNhd ℂ tail_coeff (C.overlap i j) := by
          intro z₀ hz₀
          have hτpA : AnalyticAt ℂ (fun p : ℂ × P9Pt => τprev p.1 p.2) (0, z₀) :=
            Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun l hl =>
              (AnalyticAt.comp (g := τk i j l) (f := Prod.snd)
                (hprev_τ l (Finset.mem_range.1 hl) z₀ hz₀) analyticAt_snd).fun_mul
                (analyticAt_fst.pow l)
          have hτp0 : τprev 0 z₀ = ft2HitTime i j z₀ := by
            dsimp only [τprev]
            rw [Finset.sum_range_succ']
            have hrest : ∑ l ∈ Finset.range m, τk i j (l + 1) z₀ * (0 : ℂ) ^ (l + 1) = 0 :=
              Finset.sum_eq_zero fun l _ => by rw [zero_pow (Nat.succ_ne_zero l), mul_zero]
            rw [hrest, zero_add, pow_zero, mul_one]
            show ampTaylorCoeff (fun ε => R.lift.hitTime ε i j z₀) 0 = _
            simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
              iteratedDeriv_zero]
            exact hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z₀ hz₀
          have hhit_in : τprev 0 z₀ ∈ ball (0 : ℂ) ρ₀ := by
            rw [hτp0, mem_ball_zero_iff]; exact hfit.2.2 i j z₀ hz₀
          have hXtailA : AnalyticAt ℂ Xtail (0, (z₀, τprev 0 z₀)) :=
            Finset.analyticAt_fun_sum (Finset.range (N + 1)) fun l hl =>
              (analyticAt_fst.pow (l + 1)).fun_mul
                (AnalyticAt.comp (g := fun p : P9Pt × ℂ => xk i (l + 1) p.1 p.2 b) (f := Prod.snd)
                  (hxk_holo i (l + 1) (by have := Finset.mem_range.1 hl; omega) b
                    (z₀, τprev 0 z₀) ⟨(hGraph.1.2.1 i j).2 hz₀, hhit_in⟩) analyticAt_snd)
          have hcompA : AnalyticAt ℂ (fun p : ℂ × P9Pt => Xtail (p.1, (p.2, τprev p.1 p.2))) (0, z₀) :=
            AnalyticAt.comp (g := Xtail) (f := fun p : ℂ × P9Pt => (p.1, (p.2, τprev p.1 p.2)))
              hXtailA (analyticAt_fst.prod (analyticAt_snd.prod hτpA))
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hcompA.eventually_analyticAt
          have hAon : AnalyticOnNhd ℂ (fun p : ℂ × P9Pt => Xtail (p.1, (p.2, τprev p.1 p.2)))
              (ball (0 : ℂ) δ ×ˢ ball z₀ δ) :=
            fun p hp => hball (by rw [← ball_prod_same]; exact hp)
          exact (C_6_amp_coeff_spatial_deriv P9Pt (ball z₀ δ) δ _ isOpen_ball hδ hAon).1
            (m + 1) z₀ (mem_ball_self hδ)
        intro z₀ hz₀
        have hform_ana : AnalyticAt ℂ (fun z => ft2Sign i * (rhs_coeff z - tail_coeff z)) z₀ :=
          analyticAt_const.fun_mul ((hrhs_holo z₀ hz₀).fun_sub (htail_holo z₀ hz₀))
        refine hform_ana.congr ?_
        refine Filter.eventually_of_mem ((hGraph.1.2.1 i j).1.mem_nhds hz₀) fun z hz => ?_
        have hz_ch : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hz
        have hτA : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 :=
          (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
        have hτ0 : R.lift.hitTime 0 i j z = ft2HitTime i j z :=
          hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
        have hτ0_in : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀ := by
          rw [hτ0, mem_ball_zero_iff]; exact hfit.2.2 i j z hz
        have hray_land : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) b) =
            jetTrunc (N + 1) (fun ε => RHS (ε, z)) := by
          have h1 := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1 b
          rw [hCan.2.2.2.2.2.2.2.1] at h1; exact h1
        let Xpoly_b : ℂ × ℂ → ℂ := fun p => ft2Sign i * p.2 + Xtail (p.1, (z, p.2))
        have hXpoly_eq : ∀ s ∈ ball (0 : ℂ) ρ₀,
            jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z s b - Xpoly_b (ε, s)) = 0 := by
          intro s hs
          have hxA_s : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z s b) 0 :=
            rtbc_slice_eps ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) s
              (by rw [hCan.2.2.1]; exact hs)).1 b)
          have hx0_b : xk i 0 z s b = ft2Sign i * s := by
            show ampTaylorCoeff (fun ε => R.lift.rayPoint ε i z s b) 0 = ft2Sign i * s
            simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
              iteratedDeriv_zero]
            rw [(hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz_ch hs).1]
            dsimp only [b]
            rcases i with ⟨_ | _, _ | _⟩ <;>
              simp [ft2RayPoint, ft2RayBase, ft2RayDir, ft2Coord, ft2Sign, p1Hat, p1Other]
          have hXpoly_sum : (fun ε => Xpoly_b (ε, s)) =
              fun ε => ∑ l ∈ Finset.range (N + 2), xk i l z s b * ε ^ l := funext fun ε => by
            rw [Finset.sum_range_succ']
            simp only [pow_zero, mul_one, hx0_b, Xpoly_b, Xtail]
            rw [add_comm]; congr 1
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          have hXpA : AnalyticAt ℂ (fun ε => Xpoly_b (ε, s)) 0 := by
            rw [hXpoly_sum]
            exact Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun l _ =>
              analyticAt_const.fun_mul (analyticAt_id.pow l)
          rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hxA_s hXpA, hXpoly_sum,
            hJC.2.1.2.2.2.2.2.2.2.2.2.2.1 (N + 1), sub_self]
        have hXtail2A : AnalyticAt ℂ (fun p : ℂ × ℂ => Xtail (p.1, (z, p.2)))
            (0, R.lift.hitTime 0 i j z) :=
          Finset.analyticAt_fun_sum (Finset.range (N + 1)) fun l hl =>
            (analyticAt_fst.pow (l + 1)).fun_mul
              (AnalyticAt.comp (g := fun q : P9Pt × ℂ => xk i (l + 1) q.1 q.2 b)
                (f := fun p : ℂ × ℂ => (z, p.2))
                (hxk_holo i (l + 1) (by have := Finset.mem_range.1 hl; omega) b
                  (z, R.lift.hitTime 0 i j z) ⟨hz_ch, hτ0_in⟩)
                (analyticAt_const.prod analyticAt_snd))
        have hHdiffA : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b - Xpoly_b p)
            (0, R.lift.hitTime 0 i j z) :=
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _
            (by rw [hCan.2.2.1]; exact hτ0_in)).1 b).fun_sub
            ((analyticAt_const.fun_mul analyticAt_snd).fun_add hXtail2A)
        have hcomp0 := hJC.2.1.2.2.2.2.2.2.2.2.1 (N + 1)
          (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b - Xpoly_b p)
          (fun ε => R.lift.hitTime ε i j z) hHdiffA hτA
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) hXpoly_eq)
        have hray_A : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) b) 0 :=
          AnalyticAt.comp (g := fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b)
            (f := fun ε => (ε, R.lift.hitTime ε i j z))
            ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _
              (by rw [hCan.2.2.1]; exact hτ0_in)).1 b) (analyticAt_id.prod hτA)
        have hXtail_τA : AnalyticAt ℂ (fun ε => Xtail (ε, (z, R.lift.hitTime ε i j z))) 0 :=
          AnalyticAt.comp (g := fun p : ℂ × ℂ => Xtail (p.1, (z, p.2)))
            (f := fun ε => (ε, R.lift.hitTime ε i j z)) hXtail2A (analyticAt_id.prod hτA)
        have hXpoly_τA : AnalyticAt ℂ (fun ε => Xpoly_b (ε, R.lift.hitTime ε i j z)) 0 :=
          (analyticAt_const.fun_mul hτA).fun_add hXtail_τA
        rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hray_A hXpoly_τA] at hcomp0
        have hland_poly : jetTrunc (N + 1) (fun ε => ft2Sign i * R.lift.hitTime ε i j z +
            Xtail (ε, (z, R.lift.hitTime ε i j z))) = jetTrunc (N + 1) (fun ε => RHS (ε, z)) :=
          (sub_eq_zero.1 hcomp0).symm.trans hray_land
        have hXt_const : ∀ᶠ s : Fin 1 → ℂ in 𝓝 (fun _ => R.lift.hitTime 0 i j z),
            Xtail (0, (z, s 0)) = Xtail (0, (z, R.lift.hitTime 0 i j z)) :=
          Filter.Eventually.of_forall fun _ => by
            dsimp only [Xtail]
            simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero]
        have hXt_1A : AnalyticAt ℂ (fun q : ℂ × (Fin 1 → ℂ) => Xtail (q.1, (z, q.2 0)))
            (0, fun _ => R.lift.hitTime 0 i j z) :=
          AnalyticAt.comp (g := fun p : ℂ × ℂ => Xtail (p.1, (z, p.2)))
            (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0)) hXtail2A
            (analyticAt_fst.prod
              (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
                ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _)
                analyticAt_snd))
        have hτprev_eps : AnalyticAt ℂ (fun ε => τprev ε z) 0 :=
          Finset.analyticAt_fun_sum (Finset.range (m + 1)) fun l _ =>
            analyticAt_const.fun_mul (analyticAt_id.pow l)
        have hjet_τ : jetTruncVec m (fun ε (_ : Fin 1) => R.lift.hitTime ε i j z) =
            jetTruncVec m (fun ε (_ : Fin 1) => τprev ε z) := funext fun _ =>
          (hJC.2.1.2.2.2.2.2.2.2.2.2.2.1 m _).symm
        have htail_eq := hJC.2.1.2.2.2.2.2.2.2.2.2.1 m
          (fun q : ℂ × (Fin 1 → ℂ) => Xtail (q.1, (z, q.2 0)))
          (fun ε _ => R.lift.hitTime ε i j z) (fun ε _ => τprev ε z)
          hXt_1A (fun _ => hτA) (fun _ => hτprev_eps) hXt_const hjet_τ
        have hcoeff_land := (hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _ _).1 hland_poly (m + 1) hk
        have hcoeff_tail := (hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (m + 1) _ _).1 htail_eq (m + 1) le_rfl
        have hadd_c : ampTaylorCoeff (fun ε => ft2Sign i * R.lift.hitTime ε i j z +
            Xtail (ε, (z, R.lift.hitTime ε i j z))) (m + 1) =
            ft2Sign i * τk i j (m + 1) z + tail_coeff z := by
          have h1 := hJC.1.2.2.2.2.2.1 (m + 1)
            ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ft2Sign i) 0).fun_mul hτA) hXtail_τA
          rw [hJC.1.2.2.2.2.2.2.1 (m + 1)
            (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ft2Sign i) 0) hτA,
            hJC.1.2.2.1] at h1
          have h3 : jetCoeff (m + 1) (algebraMap ℂ (JetAlgebra (m + 1)) (ft2Sign i) *
              jetTrunc (m + 1) (fun ε => R.lift.hitTime ε i j z) +
              jetTrunc (m + 1) (fun ε => Xtail (ε, (z, R.lift.hitTime ε i j z)))) (m + 1) =
              ft2Sign i * τk i j (m + 1) z +
                ampTaylorCoeff (fun ε => Xtail (ε, (z, R.lift.hitTime ε i j z))) (m + 1) := by
            rw [(C_5_jet_coeff_basic (m + 1)).1, ← Algebra.smul_def,
              (C_5_jet_coeff_basic (m + 1)).2.1, C_6_jet_coeff_trunc_formula,
              C_6_jet_coeff_trunc_formula]
            simp [τk]
          have h4 := C_6_jet_coeff_trunc_formula (m + 1)
            (fun ε => ft2Sign i * R.lift.hitTime ε i j z + Xtail (ε, (z, R.lift.hitTime ε i j z)))
            (m + 1)
          rw [h1, h3] at h4
          simp only [le_refl, ↓reduceIte] at h4
          dsimp only at hcoeff_tail
          rw [← h4, hcoeff_tail]
        rw [hadd_c] at hcoeff_land
        have hsg : ft2Sign i * ft2Sign i = 1 := by unfold ft2Sign; split_ifs <;> norm_num
        calc ft2Sign i * (rhs_coeff z - tail_coeff z)
            = ft2Sign i * (ft2Sign i * τk i j (m + 1) z) := by
                dsimp only [rhs_coeff]; rw [← hcoeff_land]; ring
          _ = (ft2Sign i * ft2Sign i) * τk i j (m + 1) z := (mul_assoc _ _ _).symm
          _ = τk i j (m + 1) z := by rw [hsg, one_mul]
  exact ⟨hxk_holo, hτk_holo⟩

/-! ### Section 3: Top-level polynomialized ray/hit-time definitions and `U_poly` -/

private def rtbcXpoly (N : ℕ) (R : SourceStageReadout) (i : K5Chart) (ε : ℂ) (z : P9Pt) (t : ℂ) (a : Index) : ℂ :=
  ∑ k ∈ Finset.range (N + 2), ampTaylorCoeff (fun e => R.lift.rayPoint e i z t a) k * ε ^ k

private def rtbcTauPoly (N : ℕ) (R : SourceStageReadout) (i j : K5Chart) (ε : ℂ) (z : P9Pt) : ℂ :=
  ∑ k ∈ Finset.range (N + 2), ampTaylorCoeff (fun e => R.lift.hitTime e i j z) k * ε ^ k

private def rtbcApoly (N : ℕ) (Λ : ℂ) (R : SourceStageReadout) (i : K5Chart) (p : (ℂ × P9Pt) × ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  trConnMat (p.1.1 * Λ) (R.lift.rawMetric p.1.1) (rtbcXpoly N R i p.1.1 p.1.2 p.2)
    (deriv (rtbcXpoly N R i p.1.1 p.1.2) p.2)

private def rtbcOmega (N : ℕ) (Λ : ℂ) (R : SourceStageReadout) (ρ₀ : ℝ) (i : K5Chart) :
    Set ((ℂ × P9Pt) × ℂ) :=
  {p | p.2 ∈ ball (0 : ℂ) ρ₀ ∧
    ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 →
      (σ : ℂ) * p.2 ∈ ball (0 : ℂ) ρ₀ ∧
      ∀ l k : Fin 6, AnalyticAt ℂ (fun q => rtbcApoly N Λ R i q l k) (p.1, (σ : ℂ) * p.2)}

private theorem rtbc_rawMetric_det_ne_zero {N : ℕ}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {y : MPt} (hy : y ∈ ball (0 : MPt) r_pt) :
    (R.lift.rawMetric 0 y).det ≠ 0 := by
  have hAdet := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 y (by rw [hCan.1]; exact hy)).1
  have hd0 := (hDen y hy).2.1
  have hraw_eq : R.lift.rawMetric 0 y = (d 0 y ^ 2)⁻¹ • R.lift.auxMetric 0 y := by
    rw [hCan.2.2.2.2.2.2.1, hCan.2.2.2.2.2.1]; rfl
  rw [hraw_eq, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hd0))) hAdet

private theorem rtbc_xpoly_props [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R) :
    (∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀,
      rtbcXpoly N R i 0 z t = ft2RayPoint i z t) ∧
    (∀ i j : K5Chart, ∀ z ∈ C.overlap i j,
      rtbcTauPoly N R i j 0 z = ft2HitTime i j z) ∧
    (∀ i : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 a) ((ε₀, z₀), t₀)) ∧
    (∀ i : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      (fun p : (ℂ × P9Pt) × ℂ => deriv (rtbcXpoly N R i p.1.1 p.1.2) p.2 a) =ᶠ[𝓝 ((ε₀, z₀), t₀)]
        fun p => deriv (fun s => rtbcXpoly N R i p.1.1 p.1.2 s a) p.2) ∧
    (∀ i : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => deriv (rtbcXpoly N R i p.1.1 p.1.2) p.2 a) ((ε₀, z₀), t₀)) ∧
    (∀ i j : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.overlap i j,
      AnalyticAt ℂ (fun p : ℂ × P9Pt => rtbcTauPoly N R i j p.1 p.2) (ε₀, z₀)) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  obtain ⟨hxk_holo, hτk_holo⟩ := rtbc_ray_hit_holo C d B R hP hGraph hCan
  have hX0 : ∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀,
      rtbcXpoly N R i 0 z t = ft2RayPoint i z t := by
    intro i z hz t ht
    funext a; unfold rtbcXpoly
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range (N + 1),
        ampTaylorCoeff (fun e => R.lift.rayPoint e i z t a) (k + 1) * (0 : ℂ) ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
    rw [hrest, zero_add, pow_zero, mul_one]
    simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_zero]
    exact congrFun (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz ht).1 a
  have hτ0 : ∀ i j : K5Chart, ∀ z ∈ C.overlap i j, rtbcTauPoly N R i j 0 z = ft2HitTime i j z := by
    intro i j z hz
    unfold rtbcTauPoly
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range (N + 1),
        ampTaylorCoeff (fun e => R.lift.hitTime e i j z) (k + 1) * (0 : ℂ) ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
    rw [hrest, zero_add, pow_zero, mul_one]
    simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_zero]
    exact hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
  have hXA : ∀ i : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 a) ((ε₀, z₀), t₀) :=
    fun i ε₀ z₀ hz₀ t₀ ht₀ a =>
      Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun k hk =>
        (AnalyticAt.comp (g := fun q : P9Pt × ℂ => ampTaylorCoeff (fun e => R.lift.rayPoint e i q.1 q.2 a) k)
          (f := fun p : (ℂ × P9Pt) × ℂ => (p.1.2, p.2))
          (hxk_holo i k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) a (z₀, t₀) ⟨hz₀, ht₀⟩)
          ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)).fun_mul
          ((analyticAt_fst.comp analyticAt_fst).pow k)
  have hdcoord : ∀ i : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      (fun p : (ℂ × P9Pt) × ℂ => deriv (rtbcXpoly N R i p.1.1 p.1.2) p.2 a) =ᶠ[𝓝 ((ε₀, z₀), t₀)]
        fun p => deriv (fun s => rtbcXpoly N R i p.1.1 p.1.2 s a) p.2 := by
    intro i ε₀ z₀ hz₀ t₀ ht₀ a
    have hev : ∀ᶠ p : (ℂ × P9Pt) × ℂ in 𝓝 ((ε₀, z₀), t₀), ∀ c : Index,
        AnalyticAt ℂ (fun s => rtbcXpoly N R i p.1.1 p.1.2 s c) p.2 := by
      rw [Filter.eventually_all]; intro c
      exact (hXA i ε₀ z₀ hz₀ t₀ ht₀ c).eventually_analyticAt.mono fun p hp => rtbc_slice_snd hp
    exact hev.mono fun p hp =>
      congrFun (hJC.2.1.1 fun c => (hp c).differentiableAt.hasDerivAt).deriv a
  have hdA : ∀ i : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => deriv (rtbcXpoly N R i p.1.1 p.1.2) p.2 a) ((ε₀, z₀), t₀) :=
    fun i ε₀ z₀ hz₀ t₀ ht₀ a => (hJC.2.1.2.1 (hXA i ε₀ z₀ hz₀ t₀ ht₀ a)).congr (hdcoord i ε₀ z₀ hz₀ t₀ ht₀ a).symm
  have hτA : ∀ i j : K5Chart, ∀ ε₀ : ℂ, ∀ z₀ ∈ C.overlap i j,
      AnalyticAt ℂ (fun p : ℂ × P9Pt => rtbcTauPoly N R i j p.1 p.2) (ε₀, z₀) :=
    fun i j ε₀ z₀ hz₀ =>
      Finset.analyticAt_fun_sum (Finset.range (N + 2)) fun k hk =>
        (AnalyticAt.comp (g := fun z : P9Pt => ampTaylorCoeff (fun e => R.lift.hitTime e i j z) k)
          (f := Prod.snd) (hτk_holo i j k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) z₀ hz₀) analyticAt_snd).fun_mul
          (analyticAt_fst.pow k)
  exact ⟨hX0, hτ0, hXA, hdcoord, hdA, hτA⟩

private theorem rtbc_poly_transport_exists [BundleCocHyp T_holo_linear_ode_star] [BundleCocHyp T_holo_osgood] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R) :
    (∀ i : K5Chart, IsOpen (rtbcOmega N Λ R ρ₀ i)) ∧
    (∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀, ((0, z), t) ∈ rtbcOmega N Λ R ρ₀ i) ∧
    (∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ l k : Fin 6,
      AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => rtbcApoly N Λ R i p l k) ((0, z), t)) ∧
    ∃ U_poly : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i : K5Chart, ∀ l k : Fin 6, AnalyticOnNhd ℂ (fun p => U_poly i p l k) (rtbcOmega N Λ R ρ₀ i)) ∧
      (∀ i : K5Chart, ∀ p ∈ rtbcOmega N Λ R ρ₀ i, U_poly i (p.1, 0) = 1) ∧
      ∀ i : K5Chart, ∀ p ∈ rtbcOmega N Λ R ρ₀ i, ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun s => (U_poly i (p.1, s)).mulVec u)
          (-((rtbcApoly N Λ R i p * U_poly i p).mulVec u)) p.2 := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  obtain ⟨hX0, _, hXA, _, hdA, _⟩ := rtbc_xpoly_props C d B R hP hGraph hCan
  have hApolyA : ∀ i : K5Chart, ∀ z₀ ∈ C.chart i, ∀ t₀ ∈ ball (0 : ℂ) ρ₀, ∀ l k : Fin 6,
      AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => rtbcApoly N Λ R i p l k) ((0, z₀), t₀) := by
    intro i z₀ hz₀ t₀ ht₀ l k
    have hy0_in : rtbcXpoly N R i 0 z₀ t₀ ∈ ball (0 : MPt) r_pt := by
      rw [hX0 i z₀ hz₀ t₀ ht₀]; exact hJC.2.2.2.2.2.2.2.1 hfit hz₀ ht₀
    have hgA := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hy0_in)).2
    have hdet := rtbc_rawMetric_det_ne_zero C d B R hDen hCan hy0_in
    exact AnalyticAt.comp
      (g := fun q : ℂ × (MPt × MPt) => trConnMat (q.1 * Λ) (R.lift.rawMetric q.1) q.2.1 q.2.2 l k)
      (f := fun p : (ℂ × P9Pt) × ℂ => (p.1.1, (rtbcXpoly N R i p.1.1 p.1.2 p.2, deriv (rtbcXpoly N R i p.1.1 p.1.2) p.2)))
      (rtbc_trConnMat_joint_analyticAt Λ R.lift.rawMetric hgA hdet l k)
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((AnalyticAt.pi (hXA i 0 z₀ hz₀ t₀ ht₀)).prod (AnalyticAt.pi (hdA i 0 z₀ hz₀ t₀ ht₀))))
  have hΩ_open : ∀ i : K5Chart, IsOpen (rtbcOmega N Λ R ρ₀ i) := fun i => by
    refine rtbc_open_star_subset (W := {p : (ℂ × P9Pt) × ℂ | p.2 ∈ ball (0 : ℂ) ρ₀ ∧
      ∀ l k : Fin 6, AnalyticAt ℂ (fun q => rtbcApoly N Λ R i q l k) p}) ?_
    have h1 : IsOpen {p : (ℂ × P9Pt) × ℂ | p.2 ∈ ball (0 : ℂ) ρ₀} := isOpen_ball.preimage continuous_snd
    have h2 : IsOpen {p : (ℂ × P9Pt) × ℂ | ∀ l k : Fin 6, AnalyticAt ℂ (fun q => rtbcApoly N Λ R i q l k) p} := by
      have : {p : (ℂ × P9Pt) × ℂ | ∀ l k : Fin 6, AnalyticAt ℂ (fun q => rtbcApoly N Λ R i q l k) p} =
          ⋂ (l : Fin 6) (k : Fin 6), {p | AnalyticAt ℂ (fun q => rtbcApoly N Λ R i q l k) p} := by ext p; simp
      rw [this]
      exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun k =>
        isOpen_iff_mem_nhds.2 fun p hp => hp.eventually_analyticAt
    exact h1.inter h2
  have hΩ_zero : ∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀, ((0, z), t) ∈ rtbcOmega N Λ R ρ₀ i := by
    intro i z hz t ht
    refine ⟨ht, fun σ hσ => ?_⟩
    have hst : (σ : ℂ) * t ∈ ball (0 : ℂ) ρ₀ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
      exact (mul_le_of_le_one_left (norm_nonneg t) hσ.2).trans_lt (mem_ball_zero_iff.1 ht)
    exact ⟨hst, fun l k => hApolyA i z hz _ hst l k⟩
  have hU_exists : ∀ i : K5Chart, ∃ U : (ℂ × P9Pt) × ℂ → Matrix (Fin 6) (Fin 6) ℂ,
      (∀ l k : Fin 6, AnalyticOnNhd ℂ (fun p => U p l k) (rtbcOmega N Λ R ρ₀ i)) ∧
      (∀ p ∈ rtbcOmega N Λ R ρ₀ i, U (p.1, 0) = 1) ∧
      ∀ p ∈ rtbcOmega N Λ R ρ₀ i, ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun s => (U (p.1, s)).mulVec u) (-((rtbcApoly N Λ R i p * U p).mulVec u)) p.2 := by
    intro i
    have hΩ_star : ∀ p ∈ rtbcOmega N Λ R ρ₀ i, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ rtbcOmega N Λ R ρ₀ i := by
      rintro ⟨q, t⟩ ⟨ht, hW⟩ σ hσ
      refine ⟨?_, fun τ hτ => ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
        exact (mul_le_of_le_one_left (norm_nonneg t) hσ.2).trans_lt (mem_ball_zero_iff.1 ht)
      · have hprod : τ * σ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hτ.1 hσ.1, (mul_le_of_le_one_left hσ.1 hτ.2).trans hσ.2⟩
        have heq : (τ : ℂ) * ((σ : ℂ) * t) = ((τ * σ : ℝ) : ℂ) * t := by push_cast; ring
        rw [heq]; exact hW (τ * σ) hprod
    have hA_diff : ∀ l k : Fin 6, DifferentiableOn ℂ (fun p => rtbcApoly N Λ R i p l k) (rtbcOmega N Λ R ρ₀ i) := fun l k p hp => by
      have h1 := (hp.2 1 ⟨zero_le_one, le_rfl⟩).2 l k
      have hp1 : (p.1, ((1 : ℝ) : ℂ) * p.2) = p := by simp
      rw [hp1] at h1
      exact h1.differentiableAt.differentiableWithinAt
    obtain ⟨U, hU_diff, hU_init, hU_ode⟩ :=
      C_holo_linear_ode_star (ℂ × P9Pt) (rtbcOmega N Λ R ρ₀ i) (rtbcApoly N Λ R i) (hΩ_open i) hΩ_star hA_diff
    exact ⟨U, fun l k => C_holo_osgood ((ℂ × P9Pt) × ℂ) (rtbcOmega N Λ R ρ₀ i) (fun p => U p l k) (hΩ_open i) (hU_diff l k),
      hU_init, hU_ode⟩
  choose U_poly hU_ana hU_init hU_ode using hU_exists
  exact ⟨hΩ_open, hΩ_zero, hApolyA, U_poly, hU_ana, hU_init, hU_ode⟩

/-- Per-ray agreement `U_poly i ((ε, z), t) ≡ U_z ε t (mod ε^(N+2))`. -/
private theorem rtbc_poly_transport_eq_ray [BundleCocHyp T_5_4_strict_ray_tractor_transport_v1] [BundleCocHyp T_4_2_tractor_linear] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] [BundleCocHyp T_6_jet_multivariate_comp_inner] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (U_poly : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hΩ_open : ∀ i : K5Chart, IsOpen (rtbcOmega N Λ R ρ₀ i))
    (hΩ_zero : ∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀, ((0, z), t) ∈ rtbcOmega N Λ R ρ₀ i)
    (hApolyA : ∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ l k : Fin 6,
      AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => rtbcApoly N Λ R i p l k) ((0, z), t))
    (hU_ana : ∀ i : K5Chart, ∀ l k : Fin 6, AnalyticOnNhd ℂ (fun p => U_poly i p l k) (rtbcOmega N Λ R ρ₀ i))
    (hU_init : ∀ i : K5Chart, ∀ p ∈ rtbcOmega N Λ R ρ₀ i, U_poly i (p.1, 0) = 1)
    (hU_ode : ∀ i : K5Chart, ∀ p ∈ rtbcOmega N Λ R ρ₀ i, ∀ u : Fin 6 → ℂ,
      HasDerivAt (fun s => (U_poly i (p.1, s)).mulVec u)
        (-((rtbcApoly N Λ R i p * U_poly i p).mulVec u)) p.2)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) :
    ∃ (U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ),
      IsSourceRayTractorTransport Λ R i z U ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
        Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
        ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
          ((Uinv p.1 p.2 * trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
            (deriv (R.lift.rayPoint p.1 i z) p.2)) a b) p.2) ∧
      ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6,
        jetTrunc (N + 1) (fun ε => U_poly i ((ε, z), t) a b) =
          jetTrunc (N + 1) (fun ε => U ε t a b) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hX0, _, hXA, hdcoord, _, _⟩ := rtbc_xpoly_props C d B R hP hGraph hCan
  obtain ⟨U, Uinv, hU_tr, hUinvA, hUinv0, hUinv_prop⟩ :=
    C_5_4_strict_ray_tractor_transport_v1.2.1 Λ C d B R hGraph hDen hCan hz
  refine ⟨U, Uinv, hU_tr, hUinvA, hUinv0, hUinv_prop, ?_⟩
  have hA_eq : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ l k : Fin 6,
      jetTrunc (N + 1) (fun ε => rtbcApoly N Λ R i ((ε, z), s) l k) =
        jetTrunc (N + 1) (fun ε => trConnMat (ε * Λ) (R.lift.rawMetric ε)
          (R.lift.rayPoint ε i z s) (deriv (R.lift.rayPoint ε i z) s) l k) := by
    intro s hs l k
    have hy0_in : R.lift.rayPoint 0 i z s ∈ ball (0 : MPt) r_pt :=
      (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2
    have hX0_eq : rtbcXpoly N R i 0 z s = R.lift.rayPoint 0 i z s := by
      rw [hX0 i z hz s hs, (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).1]
    have hray_tA : ∀ u ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
        AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 a) (0, u) := fun u hu a =>
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) u (by rw [hCan.2.2.1]; exact hu)).1 a
    have hX_tA : ∀ u ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
        AnalyticAt ℂ (fun p : ℂ × ℂ => rtbcXpoly N R i p.1 z p.2 a) (0, u) := fun u hu a =>
      AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 a)
        (f := fun p : ℂ × ℂ => ((p.1, z), p.2)) (hXA i 0 z hz u hu a)
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
    have hjet_pos : ∀ u ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
        jetTrunc (N + 1) (fun ε => rtbcXpoly N R i ε z u a) =
          jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z u a) := fun u _ a =>
      hJC.2.1.2.2.2.2.2.2.2.2.2.2.1 (N + 1) (fun ε => R.lift.rayPoint ε i z u a)
    have hdray_coord : ∀ a : Index,
        (fun ε => deriv (R.lift.rayPoint ε i z) s a) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => deriv (fun u => R.lift.rayPoint ε i z u a) s := fun a => by
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c : Index, AnalyticAt ℂ (fun u => R.lift.rayPoint ε i z u c) s := by
        rw [Filter.eventually_all]; intro c
        exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
          (hray_tA s hs c).eventually_analyticAt).mono fun ε hε => rtbc_slice_snd hε
      exact hev.mono fun ε hε =>
        congrFun (hJC.2.1.1 fun c => (hε c).differentiableAt.hasDerivAt).deriv a
    have hdX_coord : ∀ a : Index,
        (fun ε => deriv (rtbcXpoly N R i ε z) s a) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => deriv (fun u => rtbcXpoly N R i ε z u a) s := fun a =>
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => z) 0)).prodMk
        (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
        (hdcoord i 0 z hz s hs a)
    have hjet_vel : ∀ a : Index,
        jetTrunc (N + 1) (fun ε => deriv (rtbcXpoly N R i ε z) s a) =
          jetTrunc (N + 1) (fun ε => deriv (R.lift.rayPoint ε i z) s a) := fun a => by
      rw [hJC.1.2.1 (N + 1) (hdX_coord a), hJC.1.2.1 (N + 1) (hdray_coord a)]
      exact hJC.2.1.2.2.2.1 (N + 1) (F := fun p : ℂ × ℂ => rtbcXpoly N R i p.1 z p.2 a)
        (G := fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 a) (hX_tA s hs a) (hray_tA s hs a)
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hs) fun u hu => hjet_pos u hu a)
    let Y₁ : ℂ → Bool × Index → ℂ := fun ε bi =>
      if bi.1 then deriv (rtbcXpoly N R i ε z) s bi.2 else rtbcXpoly N R i ε z s bi.2
    let Y₂ : ℂ → Bool × Index → ℂ := fun ε bi =>
      if bi.1 then deriv (R.lift.rayPoint ε i z) s bi.2 else R.lift.rayPoint ε i z s bi.2
    have hY1A : AnalyticAt ℂ Y₁ 0 := AnalyticAt.pi fun bi => by
      rcases bi with ⟨b', a'⟩
      cases b' with
      | false =>
        exact rtbc_slice_eps (hX_tA s hs a')
      | true =>
        exact (rtbc_slice_eps (hJC.2.1.2.1 (hX_tA s hs a'))).congr (hdX_coord a').symm
    have hY2A : AnalyticAt ℂ Y₂ 0 := AnalyticAt.pi fun bi => by
      rcases bi with ⟨b', a'⟩
      cases b' with
      | false =>
        exact rtbc_slice_eps (hray_tA s hs a')
      | true =>
        exact (rtbc_slice_eps (hJC.2.1.2.1 (hray_tA s hs a'))).congr (hdray_coord a').symm
    have hjet_Y : jetTruncVec (N + 1) Y₁ = jetTruncVec (N + 1) Y₂ := funext fun bi => by
      rcases bi with ⟨b', a'⟩
      cases b' with
      | false =>
        exact hjet_pos s hs a'
      | true =>
        exact hjet_vel a'
    let F : ℂ × (Bool × Index → ℂ) → ℂ := fun q =>
      trConnMat (q.1 * Λ) (R.lift.rawMetric q.1) (fun a => q.2 (false, a)) (fun a => q.2 (true, a)) l k
    have hFA : AnalyticAt ℂ F (0, Y₁ 0) := by
      have hgA := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hy0_in)).2
      have hF0 := rtbc_trConnMat_joint_analyticAt Λ R.lift.rawMetric hgA
        (rtbc_rawMetric_det_ne_zero C d B R hDen hCan hy0_in) l k (v₀ := fun a => Y₁ 0 (true, a))
      rw [← hX0_eq] at hF0
      exact AnalyticAt.comp
        (g := fun p : ℂ × (MPt × MPt) => trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) p.2.1 p.2.2 l k)
        (f := fun q : ℂ × (Bool × Index → ℂ) => (q.1, (fun a => q.2 (false, a), fun a => q.2 (true, a))))
        hF0 (analyticAt_fst.prod
          ((AnalyticAt.pi fun a => AnalyticAt.comp (g := fun w : Bool × Index → ℂ => w (false, a))
            (f := Prod.snd) ((ContinuousLinearMap.proj (false, a) : (Bool × Index → ℂ) →L[ℂ] ℂ).analyticAt _)
            analyticAt_snd).prod
           (AnalyticAt.pi fun a => AnalyticAt.comp (g := fun w : Bool × Index → ℂ => w (true, a))
            (f := Prod.snd) ((ContinuousLinearMap.proj (true, a) : (Bool × Index → ℂ) →L[ℂ] ℂ).analyticAt _)
            analyticAt_snd)))
    exact C_6_jet_multivariate_comp_inner (Bool × Index) (N + 1) F Y₁ Y₂ hY1A hY2A hFA hjet_Y
  intro t ht a b
  let w : ℂ → ℂ → Fin 6 → ℂ := fun ε s => (U_poly i ((ε, z), s)).mulVec (Pi.single b 1)
  have hw_apply : ∀ ε s q, w ε s q = U_poly i ((ε, z), s) q b := fun ε s q => by
    simp [w]
  have hwA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ q : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => w p.1 p.2 q) (0, s) :=
    fun s hs q => by
      simp_rw [hw_apply]
      exact AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => U_poly i p q b)
        (f := fun p : ℂ × ℂ => ((p.1, z), p.2))
        (hU_ana i q b ((0, z), s) (hΩ_zero i z hz s hs))
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
  have hAmat_A : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ l k : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ =>
      trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
        (deriv (R.lift.rayPoint p.1 i z) p.2) l k) (0, s) := by
    intro s hs l k
    have hy0_in := (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2
    have hgA := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hy0_in)).2
    have hxA : ∀ c : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 c) (0, s) :=
      fun c => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) s (by rw [hCan.2.2.1]; exact hs)).1 c
    have hxdA : ∀ c : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (R.lift.rayPoint p.1 i z) p.2 c) (0, s) :=
      fun c => (hJC.2.1.2.1 (hxA c)).congr (by
        have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, s), ∀ c' : Index, AnalyticAt ℂ (fun u => R.lift.rayPoint p.1 i z u c') p.2 := by
          rw [Filter.eventually_all]; intro c'
          exact (hxA c').eventually_analyticAt.mono fun p hp => rtbc_slice_snd hp
        exact hev.mono fun p hp => (congrFun (hJC.2.1.1 fun c' => (hp c').differentiableAt.hasDerivAt).deriv c).symm)
    exact AnalyticAt.comp
      (g := fun q : ℂ × (MPt × MPt) => trConnMat (q.1 * Λ) (R.lift.rawMetric q.1) q.2.1 q.2.2 l k)
      (f := fun p : ℂ × ℂ => (p.1, (R.lift.rayPoint p.1 i z p.2, deriv (R.lift.rayPoint p.1 i z) p.2)))
      (rtbc_trConnMat_joint_analyticAt Λ R.lift.rawMetric hgA
        (rtbc_rawMetric_det_ne_zero C d B R hDen hCan hy0_in) l k)
      (analyticAt_fst.prod ((AnalyticAt.pi hxA).prod (AnalyticAt.pi hxdA)))
  have hw_ode : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ q : Fin 6,
      jetTrunc (N + 1) (fun ε => deriv (fun u => w ε u q) s +
        trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
          (deriv (R.lift.rayPoint ε i z) s) (w ε s) q) = 0 := by
    intro s hs q
    have hev_Ω : ∀ᶠ ε in 𝓝 (0 : ℂ), ((ε, z), s) ∈ rtbcOmega N Λ R ρ₀ i :=
      (((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => z) 0)).prodMk
        (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
        ((hΩ_open i).mem_nhds (hΩ_zero i z hz s hs)))
    have hev : (fun ε => deriv (fun u => w ε u q) s +
          trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
            (deriv (R.lift.rayPoint ε i z) s) (w ε s) q) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ k : Fin 6,
          (trConnMat (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
            (deriv (R.lift.rayPoint ε i z) s) q k - rtbcApoly N Λ R i ((ε, z), s) q k) * w ε s k :=
      hev_Ω.mono fun ε hΩε => by
        have hd := (rtbc_hasDerivAt_pi_apply (hU_ode i ((ε, z), s) hΩε (Pi.single b 1)) q).deriv
        dsimp only [w] at hd ⊢
        rw [hd, ← trConnMat_mulVec, ← Matrix.mulVec_mulVec]
        simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
        ring
    have hAp_eps : ∀ k : Fin 6, AnalyticAt ℂ (fun ε => rtbcApoly N Λ R i ((ε, z), s) q k) 0 := fun k =>
      AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcApoly N Λ R i p q k)
        (f := fun ε : ℂ => ((ε, z), s)) (hApolyA i z hz s hs q k)
        ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
    rw [hJC.1.2.1 (N + 1) hev,
      hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun k _ =>
        ((rtbc_slice_eps (hAmat_A s hs q k)).fun_sub (hAp_eps k)).fun_mul (rtbc_slice_eps (hwA s hs k))]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hJC.1.2.2.2.2.2.2.1 (N + 1) ((rtbc_slice_eps (hAmat_A s hs q k)).fun_sub (hAp_eps k))
          (rtbc_slice_eps (hwA s hs k)),
        hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (rtbc_slice_eps (hAmat_A s hs q k)) (hAp_eps k),
        hA_eq s hs q k, sub_self, zero_mul]
  have huniq := C_5_4_strict_ray_tractor_transport_v1.2.2.1 hρ₀ Λ R i z U Uinv
    (fun s hs a' b' => hU_tr.1 s (by rw [hCan.2.2.1]; exact hs) a' b')
    hUinvA hUinv0 hUinv_prop w hwA hw_ode hAmat_A ht a
  have hw0_ev : (fun ε => ((U ε t).mulVec (w ε 0)) a) =ᶠ[𝓝 (0 : ℂ)] fun ε => U ε t a b := by
    have hev_Ω0 : ∀ᶠ ε in 𝓝 (0 : ℂ), ((ε, z), (0 : ℂ)) ∈ rtbcOmega N Λ R ρ₀ i :=
      (((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => z) 0)).prodMk
        (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        ((hΩ_open i).mem_nhds (hΩ_zero i z hz 0 (mem_ball_self hρ₀))))
    exact hev_Ω0.mono fun ε hΩε => by
      dsimp only [w]
      rw [hU_init i ((ε, z), 0) hΩε, Matrix.one_mulVec]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hw_apply] at huniq
  exact huniq.symm.trans (hJC.1.2.1 (N + 1) hw0_ev)

/-- Clauses 1, 2, 3 of the analytic tractor transition bundle `G ε i j z := U_poly i ((ε, z), rtbcTauPoly N R i j ε z)`:
joint analyticity, per-ray agreement `G ≡ U_z(hitTime)`, and diagonal identity `G_{ii} ≡ 1`. -/
private theorem rtbc_bundle_transport_diag [BundleCocHyp T_5_4_strict_ray_tractor_transport_v1] [BundleCocHyp T_4_2_tractor_linear] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] [BundleCocHyp T_6_jet_multivariate_comp_inner] [BundleCocHyp T_5_flat_charts_cocycle] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (U_poly : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hΩ_open : ∀ i : K5Chart, IsOpen (rtbcOmega N Λ R ρ₀ i))
    (hΩ_zero : ∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀, ((0, z), t) ∈ rtbcOmega N Λ R ρ₀ i)
    (hApolyA : ∀ i : K5Chart, ∀ z ∈ C.chart i, ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ l k : Fin 6,
      AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => rtbcApoly N Λ R i p l k) ((0, z), t))
    (hU_ana : ∀ i : K5Chart, ∀ l k : Fin 6, AnalyticOnNhd ℂ (fun p => U_poly i p l k) (rtbcOmega N Λ R ρ₀ i))
    (hU_init : ∀ i : K5Chart, ∀ p ∈ rtbcOmega N Λ R ρ₀ i, U_poly i (p.1, 0) = 1)
    (hU_ode : ∀ i : K5Chart, ∀ p ∈ rtbcOmega N Λ R ρ₀ i, ∀ u : Fin 6 → ℂ,
      HasDerivAt (fun s => (U_poly i (p.1, s)).mulVec u)
        (-((rtbcApoly N Λ R i p * U_poly i p).mulVec u)) p.2) :
    let G : ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ := fun ε i j z =>
      U_poly i ((ε, z), rtbcTauPoly N R i j ε z)
    (∀ i j, ∀ z ∈ C.overlap i j, ∀ a b : Fin 6,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => G v.1 i j v.2 a b) (0, z)) ∧
    (∀ i j, ∀ z ∈ C.overlap i j,
      ∃ (U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ),
        IsSourceRayTractorTransport Λ R i z U ∧
        (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) ∧
        (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) ∧
        (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
          Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
          ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
            ((Uinv p.1 p.2 * trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
              (deriv (R.lift.rayPoint p.1 i z) p.2)) a b) p.2) ∧
        ∀ a b : Fin 6,
          jetTrunc (N + 1) (fun ε => G ε i j z a b) =
            jetTrunc (N + 1) (fun ε => U ε (R.lift.hitTime ε i j z) a b)) ∧
    (∀ i, ∀ z ∈ C.chart i, ∀ a b : Fin 6,
      jetTrunc (N + 1) (fun ε => G ε i i z a b) =
        jetTrunc (N + 1) (fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) a b)) := by
  intro G
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  obtain ⟨_, hτ0, _, _, _, hτA⟩ := rtbc_xpoly_props C d B R hP hGraph hCan
  refine ⟨?_, ?_, ?_⟩
  · intro i j z hz a b
    have hz_ch : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hz
    have hτ0_in : rtbcTauPoly N R i j 0 z ∈ ball (0 : ℂ) ρ₀ := by
      rw [hτ0 i j z hz, mem_ball_zero_iff]; exact hfit.2.2 i j z hz
    exact AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => U_poly i p a b)
      (f := fun v : ℂ × P9Pt => (v, rtbcTauPoly N R i j v.1 v.2))
      (hU_ana i a b ((0, z), rtbcTauPoly N R i j 0 z) (hΩ_zero i z hz_ch _ hτ0_in))
      (analyticAt_id.prod (hτA i j 0 z hz))
  · intro i j z hz
    have hz_ch : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hz
    obtain ⟨U, Uinv, hU_tr, hUinvA, hUinv0, hUinv_prop, hU_eq⟩ :=
      rtbc_poly_transport_eq_ray Λ C d B R hP hGraph hDen hCan U_poly hΩ_open hΩ_zero hApolyA hU_ana hU_init hU_ode hz_ch
    refine ⟨U, Uinv, hU_tr, hUinvA, hUinv0, hUinv_prop, fun a b => ?_⟩
    have hτ_rayA : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
    have hτ_ray0 : R.lift.hitTime 0 i j z = ft2HitTime i j z :=
      hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
    have hτ0_in : R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀ := by
      rw [hτ_ray0, mem_ball_zero_iff]; exact hfit.2.2 i j z hz
    have hτpA : AnalyticAt ℂ (fun ε => rtbcTauPoly N R i j ε z) 0 := rtbc_slice_eps (hτA i j 0 z hz)
    have hτp0 : rtbcTauPoly N R i j 0 z = R.lift.hitTime 0 i j z := (hτ0 i j z hz).trans hτ_ray0.symm
    have hjet_τ : jetTruncVec (N + 1) (fun ε (_ : Fin 1) => rtbcTauPoly N R i j ε z) =
        jetTruncVec (N + 1) (fun ε (_ : Fin 1) => R.lift.hitTime ε i j z) :=
      funext fun _ => hJC.2.1.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _
    have hUp_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => U_poly i ((p.1, z), p.2) a b) (0, t) :=
      fun t ht => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => U_poly i p a b)
        (f := fun p : ℂ × ℂ => ((p.1, z), p.2))
        (hU_ana i a b ((0, z), t) (hΩ_zero i z hz_ch t ht))
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
    have hstep1 : jetTrunc (N + 1) (fun ε => U_poly i ((ε, z), rtbcTauPoly N R i j ε z) a b) =
        jetTrunc (N + 1) (fun ε => U_poly i ((ε, z), R.lift.hitTime ε i j z) a b) :=
      C_6_jet_multivariate_comp_inner (Fin 1) (N + 1)
        (fun q : ℂ × (Fin 1 → ℂ) => U_poly i ((q.1, z), q.2 0) a b)
        (fun ε _ => rtbcTauPoly N R i j ε z) (fun ε _ => R.lift.hitTime ε i j z)
        (AnalyticAt.pi fun _ => hτpA) (AnalyticAt.pi fun _ => hτ_rayA)
        (AnalyticAt.comp (g := fun p : ℂ × ℂ => U_poly i ((p.1, z), p.2) a b)
          (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0)) (hτp0.symm ▸ hUp_2A _ hτ0_in)
          (analyticAt_fst.prod (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
            ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _) analyticAt_snd)))
        hjet_τ
    have hstep2 : jetTrunc (N + 1) (fun ε => U_poly i ((ε, z), R.lift.hitTime ε i j z) a b) =
        jetTrunc (N + 1) (fun ε => U ε (R.lift.hitTime ε i j z) a b) := by
      have hU_2A := hU_tr.1 (R.lift.hitTime 0 i j z) (by rw [hCan.2.2.1]; exact hτ0_in) a b
      have h0 := hJC.2.1.2.2.2.2.2.2.2.2.1 (N + 1)
        (fun p : ℂ × ℂ => U_poly i ((p.1, z), p.2) a b - U p.1 p.2 a b)
        (fun ε => R.lift.hitTime ε i j z)
        ((hUp_2A _ hτ0_in).fun_sub hU_2A) hτ_rayA
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτ0_in) fun t ht => by
          rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (rtbc_slice_eps (hUp_2A t ht))
            (rtbc_slice_eps (hU_tr.1 t (by rw [hCan.2.2.1]; exact ht) a b)),
            hU_eq t ht a b, sub_self])
      have h1 : AnalyticAt ℂ (fun ε => U_poly i ((ε, z), R.lift.hitTime ε i j z) a b) 0 :=
        AnalyticAt.comp (g := fun p : ℂ × ℂ => U_poly i ((p.1, z), p.2) a b)
          (f := fun ε => (ε, R.lift.hitTime ε i j z)) (hUp_2A _ hτ0_in) (analyticAt_id.prod hτ_rayA)
      have h2 : AnalyticAt ℂ (fun ε => U ε (R.lift.hitTime ε i j z) a b) 0 :=
        AnalyticAt.comp (g := fun p : ℂ × ℂ => U p.1 p.2 a b)
          (f := fun ε => (ε, R.lift.hitTime ε i j z)) hU_2A (analyticAt_id.prod hτ_rayA)
      rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) h1 h2] at h0
      exact sub_eq_zero.1 h0
    exact hstep1.trans hstep2
  · intro i z hz a b
    have hz_ov : z ∈ C.overlap i i := by rw [(hGraph.1.2.2.1 i).1]; exact hz
    have hφ_id : ∀ ε : ℂ, ft4PolyTransition C.point ε i i z = z := fun ε => by
      funext q
      show jetLift (N + 1) (C.point i i z q) ε = z q
      rw [(hGraph.1.2.2.1 i).2 z hz q]
      exact strict_jetLift_algebraMap (N + 1) (z q) ε
    have hτ_rayA : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i i z) 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i i z hz_ov).1
    have hτ_ray0 : R.lift.hitTime 0 i i z = 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i z hz_ov).trans (rtbc_flat_hitTime_self i z)
    have hland_self : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i i z) (p1Other i.2, p1Other i.1)) =
        jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) := by
      have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i i z hz_ov).2.2.2.2.1 (p1Other i.2, p1Other i.1)
      simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw, hφ_id] at hL
      exact hL
    have hτ_zero : jetTrunc (N + 1) (fun ε => R.lift.hitTime ε i i z) = jetTrunc (N + 1) (fun _ => (0 : ℂ)) :=
      rtbc_ray_time_inj C d B R hGraph hCan hz hτ_rayA analyticAt_const hτ_ray0
        (by rw [hτ_ray0]; exact mem_ball_self hρ₀) hland_self
    have hτpA : AnalyticAt ℂ (fun ε => rtbcTauPoly N R i i ε z) 0 := rtbc_slice_eps (hτA i i 0 z hz_ov)
    have hτp0 : rtbcTauPoly N R i i 0 z = 0 := (hτ0 i i z hz_ov).trans (rtbc_flat_hitTime_self i z)
    have hjet_τp : jetTruncVec (N + 1) (fun ε (_ : Fin 1) => rtbcTauPoly N R i i ε z) =
        jetTruncVec (N + 1) (fun _ (_ : Fin 1) => (0 : ℂ)) := funext fun _ =>
      (hJC.2.1.2.2.2.2.2.2.2.2.2.2.1 (N + 1) (fun ε => R.lift.hitTime ε i i z)).trans hτ_zero
    have hUp_2A : AnalyticAt ℂ (fun p : ℂ × ℂ => U_poly i ((p.1, z), p.2) a b) (0, 0) :=
      AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => U_poly i p a b)
        (f := fun p : ℂ × ℂ => ((p.1, z), p.2))
        (hU_ana i a b ((0, z), 0) (hΩ_zero i z hz 0 (mem_ball_self hρ₀)))
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
    have hcomp := C_6_jet_multivariate_comp_inner (Fin 1) (N + 1)
      (fun q : ℂ × (Fin 1 → ℂ) => U_poly i ((q.1, z), q.2 0) a b)
      (fun ε _ => rtbcTauPoly N R i i ε z) (fun _ _ => (0 : ℂ))
      (AnalyticAt.pi fun _ => hτpA) analyticAt_const
      (AnalyticAt.comp (g := fun p : ℂ × ℂ => U_poly i ((p.1, z), p.2) a b)
        (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0)) (hτp0.symm ▸ hUp_2A)
        (analyticAt_fst.prod (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
          ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _) analyticAt_snd)))
      hjet_τp
    have hU0_ev : (fun ε => U_poly i ((ε, z), 0) a b) =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) a b :=
      ((((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => z) 0)).prodMk
        (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        ((hΩ_open i).mem_nhds (hΩ_zero i z hz 0 (mem_ball_self hρ₀))))).mono fun ε hΩε => by
          dsimp only
          rw [hU_init i ((ε, z), 0) hΩε]
    exact hcomp.trans (hJC.1.2.1 (N + 1) hU0_ev)


/-! ### Section 0: Named jet-calculus aliases -/

private theorem rtbc2_slice_eps {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ × E → F} {x : E} (hf : AnalyticAt ℂ f (0, x)) :
    AnalyticAt ℂ (fun ε => f (ε, x)) 0 :=
  AnalyticAt.comp (g := f) (f := fun ε : ℂ => (ε, x)) hf (analyticAt_id.prod analyticAt_const)

private theorem rtbc2_slice_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E × ℂ → F} {x : E} {t : ℂ} (hf : AnalyticAt ℂ f (x, t)) :
    AnalyticAt ℂ (fun s => f (x, s)) t :=
  AnalyticAt.comp (g := f) (f := fun s : ℂ => (x, s)) hf (analyticAt_const.prod analyticAt_id)

private theorem rtbc2_jetTrunc_congr [BundleCocHyp T_5_ft14_step_jet_calculus_v1] (M : ℕ) {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc M f = jetTrunc M g :=
  C_5_ft14_step_jet_calculus_v1.1.2.1 M h

private theorem rtbc2_jetTrunc_add [BundleCocHyp T_5_ft14_step_jet_calculus_v1] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε + g ε) = jetTrunc M f + jetTrunc M g :=
  C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.1 M hf hg

private theorem rtbc2_jetTrunc_mul [BundleCocHyp T_5_ft14_step_jet_calculus_v1] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε * g ε) = jetTrunc M f * jetTrunc M g :=
  C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.2.1 M hf hg

private theorem rtbc2_jetTrunc_sub [BundleCocHyp T_5_ft14_step_jet_calculus_v1] (M : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jetTrunc M (fun ε => f ε - g ε) = jetTrunc M f - jetTrunc M g :=
  C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.2.2.2.1 M hf hg

private theorem rtbc2_jetTrunc_sum [BundleCocHyp T_5_ft14_step_jet_calculus_v1] (M : ℕ) {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    jetTrunc M (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, jetTrunc M (f a) :=
  C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.2.2.2.2.1 M s f hf

private theorem rtbc2_jetTrunc_xpoly [BundleCocHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (R : SourceStageReadout) (k : K5Chart) (w' : P9Pt)
    (t : ℂ) (a : Index) :
    jetTrunc (N + 1) (fun ε => rtbcXpoly N R k ε w' t a) =
      jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε k w' t a) :=
  C_5_ft14_step_jet_calculus_v1.2.1.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _

private theorem rtbc2_jetTrunc_taupoly [BundleCocHyp T_5_ft14_step_jet_calculus_v1] (N : ℕ) (R : SourceStageReadout) (i j : K5Chart) (z : P9Pt) :
    jetTrunc (N + 1) (fun ε => rtbcTauPoly N R i j ε z) =
      jetTrunc (N + 1) (fun ε => R.lift.hitTime ε i j z) :=
  C_5_ft14_step_jet_calculus_v1.2.1.2.2.2.2.2.2.2.2.2.2.1 (N + 1) _

private theorem rtbc2_jetTrunc_eq_of_comp_eq [BundleCocHyp T_5_ft14_step_jet_calculus_v1] (M : ℕ) {F₁ F₂ : ℂ × ℂ → ℂ} {τ : ℂ → ℂ}
    (hF₁ : AnalyticAt ℂ F₁ (0, τ 0)) (hF₂ : AnalyticAt ℂ F₂ (0, τ 0))
    (hτ : AnalyticAt ℂ τ 0)
    (hloc : ∀ᶠ t in 𝓝 (τ 0), jetTrunc M (fun ε => F₁ (ε, t)) = jetTrunc M (fun ε => F₂ (ε, t))) :
    jetTrunc M (fun ε => F₁ (ε, τ ε)) = jetTrunc M (fun ε => F₂ (ε, τ ε)) := by
  have h0 : jetTrunc M (fun ε => F₁ (ε, τ ε) - F₂ (ε, τ ε)) = 0 :=
    C_5_ft14_step_jet_calculus_v1.2.1.2.2.2.2.2.2.2.2.1 M
      (fun p => F₁ p - F₂ p) τ (hF₁.fun_sub hF₂) hτ (by
        filter_upwards [hloc,
          (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) (τ 0)).eventually hF₁.eventually_analyticAt,
          (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun t : ℂ => ((0 : ℂ), t)) (τ 0)).eventually hF₂.eventually_analyticAt]
          with t ht h1 h2
        rw [rtbc2_jetTrunc_sub M (rtbc2_slice_eps h1) (rtbc2_slice_eps h2), ht, sub_self])
  have hA1 : AnalyticAt ℂ (fun ε => F₁ (ε, τ ε)) 0 :=
    AnalyticAt.comp (g := F₁) (f := fun ε => (ε, τ ε)) hF₁ (analyticAt_id.prod hτ)
  have hA2 : AnalyticAt ℂ (fun ε => F₂ (ε, τ ε)) 0 :=
    AnalyticAt.comp (g := F₂) (f := fun ε => (ε, τ ε)) hF₂ (analyticAt_id.prod hτ)
  rw [rtbc2_jetTrunc_sub M hA1 hA2] at h0
  exact sub_eq_zero.1 h0

private theorem rtbc2_jetTrunc_eq_of_comp_pi_eq [BundleCocHyp T_5_ft14_step_jet_calculus_v1] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ℕ) {F₁ F₂ : ℂ × (ι → ℂ) → ℂ} {Y : ℂ → ι → ℂ}
    (hF₁ : AnalyticAt ℂ F₁ (0, Y 0)) (hF₂ : AnalyticAt ℂ F₂ (0, Y 0))
    (hY : ∀ a : ι, AnalyticAt ℂ (fun ε => Y ε a) 0)
    (hloc : ∀ᶠ y in 𝓝 (Y 0), jetTrunc M (fun ε => F₁ (ε, y)) = jetTrunc M (fun ε => F₂ (ε, y))) :
    jetTrunc M (fun ε => F₁ (ε, Y ε)) = jetTrunc M (fun ε => F₂ (ε, Y ε)) := by
  have h0 : jetTrunc M (fun ε => F₁ (ε, Y ε) - F₂ (ε, Y ε)) = 0 :=
    C_5_ft14_step_jet_calculus_v1.2.1.2.2.2.2.2.2.2.1 M
      (fun p => F₁ p - F₂ p) Y (hF₁.fun_sub hF₂) hY (by
        filter_upwards [hloc,
          (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : ι → ℂ => ((0 : ℂ), y)) (Y 0)).eventually hF₁.eventually_analyticAt,
          (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : ι → ℂ => ((0 : ℂ), y)) (Y 0)).eventually hF₂.eventually_analyticAt]
          with y hy h1 h2
        rw [rtbc2_jetTrunc_sub M (rtbc2_slice_eps h1) (rtbc2_slice_eps h2), hy, sub_self])
  have hA1 : AnalyticAt ℂ (fun ε => F₁ (ε, Y ε)) 0 :=
    AnalyticAt.comp (g := F₁) (f := fun ε => (ε, Y ε)) hF₁ (analyticAt_id.prod (AnalyticAt.pi hY))
  have hA2 : AnalyticAt ℂ (fun ε => F₂ (ε, Y ε)) 0 :=
    AnalyticAt.comp (g := F₂) (f := fun ε => (ε, Y ε)) hF₂ (analyticAt_id.prod (AnalyticAt.pi hY))
  rw [rtbc2_jetTrunc_sub M hA1 hA2] at h0
  exact sub_eq_zero.1 h0

/-! ### Step 1: Auxiliary-metric geodesic equation for `rtbcXpoly` -/

private theorem rtbc_xpoly_geodesic [BundleCocHyp T_5_4_strict_ray_tractor_transport_v1] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] [BundleCocHyp T_6_jet_multivariate_comp_inner] [BundleCocHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {k : K5Chart} {w' : P9Pt} (hw' : w' ∈ C.chart k) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) (m : Index) :
    jetTrunc (N + 1) (fun ε =>
      deriv (fun s' => deriv (fun u' => rtbcXpoly N R k ε w' u' m) s') t +
        christoffelAction (R.lift.auxMetric ε) (rtbcXpoly N R k ε w' t)
          (deriv (rtbcXpoly N R k ε w') t) (deriv (rtbcXpoly N R k ε w') t) m) = 0 := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  obtain ⟨hX0, _, hXA, hdcoord, _, _⟩ := rtbc_xpoly_props C d B R hP hGraph hCan
  have hgeod := (C_5_4_strict_ray_tractor_transport_v1.1 C d B R hGraph hCan hw' ht).2 m
  have hray_tA : ∀ u' ∈ ball (0 : ℂ) ρ₀, ∀ a' : Index,
      AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 k w' p.2 a') (0, u') := fun u' hu' a' =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 k w' (Or.inl hw') u' (by rw [hCan.2.2.1]; exact hu')).1 a'
  have hX_tA : ∀ u' ∈ ball (0 : ℂ) ρ₀, ∀ a' : Index,
      AnalyticAt ℂ (fun p : ℂ × ℂ => rtbcXpoly N R k p.1 w' p.2 a') (0, u') := fun u' hu' a' =>
    AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R k p.1.1 p.1.2 p.2 a')
      (f := fun p : ℂ × ℂ => ((p.1, w'), p.2)) (hXA k 0 w' hw' u' hu' a')
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
  have hjet_d1 : ∀ u' ∈ ball (0 : ℂ) ρ₀, ∀ a' : Index,
      jetTrunc (N + 1) (fun ε => deriv (fun s' => rtbcXpoly N R k ε w' s' a') u') =
        jetTrunc (N + 1) (fun ε => deriv (fun s' => R.lift.rayPoint ε k w' s' a') u') :=
    fun u' hu' a' => hJC.2.1.2.2.2.1 (N + 1) (F := fun p : ℂ × ℂ => rtbcXpoly N R k p.1 w' p.2 a')
      (G := fun p : ℂ × ℂ => R.lift.rayPoint p.1 k w' p.2 a') (hX_tA u' hu' a') (hray_tA u' hu' a')
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu') fun v _ => rtbc2_jetTrunc_xpoly N R k w' v a')
  have hjet_d2 : jetTrunc (N + 1) (fun ε => deriv (fun s' => deriv (fun u' => rtbcXpoly N R k ε w' u' m) s') t) =
      jetTrunc (N + 1) (fun ε => deriv (fun s' => deriv (fun u' => R.lift.rayPoint ε k w' u' m) s') t) :=
    hJC.2.1.2.2.2.1 (N + 1)
      (F := fun p : ℂ × ℂ => deriv (fun u' => rtbcXpoly N R k p.1 w' u' m) p.2)
      (G := fun p : ℂ × ℂ => deriv (fun u' => R.lift.rayPoint p.1 k w' u' m) p.2)
      (hJC.2.1.2.1 (hX_tA t ht m)) (hJC.2.1.2.1 (hray_tA t ht m))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun u' hu' => hjet_d1 u' hu' m)
  have hdray_coord : ∀ a' : Index,
      (fun ε => deriv (R.lift.rayPoint ε k w') t a') =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (fun s' => R.lift.rayPoint ε k w' s' a') t := fun a' => by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c' : Index, AnalyticAt ℂ (fun s' => R.lift.rayPoint ε k w' s' c') t := by
      rw [Filter.eventually_all]; intro c'
      exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
        (hray_tA t ht c').eventually_analyticAt).mono fun ε hε => rtbc2_slice_snd hε
    exact hev.mono fun ε hε =>
      congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv a'
  have hd2ray_coord : (fun ε => deriv (fun s' => deriv (R.lift.rayPoint ε k w') s' m) t) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun s' => deriv (fun u' => R.lift.rayPoint ε k w' u' m) s') t := by
    have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), ∀ c' : Index, AnalyticAt ℂ (fun u' => R.lift.rayPoint p.1 k w' u' c') p.2 := by
      rw [Filter.eventually_all]; intro c'
      exact (hray_tA t ht c').eventually_analyticAt.mono fun p hp => rtbc2_slice_snd hp
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hδ) fun ε hε => ?_
    have hfeq : (fun s' => deriv (R.lift.rayPoint ε k w') s' m) =ᶠ[𝓝 t]
        fun s' => deriv (fun u' => R.lift.rayPoint ε k w' u' m) s' :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s' hs' => by
        have hmem : (ε, s') ∈ ball ((0 : ℂ), t) δ := by rw [← ball_prod_same]; exact ⟨hε, hs'⟩
        exact congrFun (hJC.2.1.1 fun c' => (hball hmem c').differentiableAt.hasDerivAt).deriv m
    exact hfeq.deriv_eq
  have hdX_coord : ∀ a' : Index,
      (fun ε => deriv (rtbcXpoly N R k ε w') t a') =ᶠ[𝓝 (0 : ℂ)]
        fun ε => deriv (fun s' => rtbcXpoly N R k ε w' s' a') t := fun a' =>
    ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => w') 0)).prodMk
      (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
      (hdcoord k 0 w' hw' t ht a')
  let Y₁ : ℂ → Bool × Index → ℂ := fun ε bi =>
    if bi.1 then deriv (rtbcXpoly N R k ε w') t bi.2 else rtbcXpoly N R k ε w' t bi.2
  let Y₂ : ℂ → Bool × Index → ℂ := fun ε bi =>
    if bi.1 then deriv (R.lift.rayPoint ε k w') t bi.2 else R.lift.rayPoint ε k w' t bi.2
  have hY1A : AnalyticAt ℂ Y₁ 0 := AnalyticAt.pi fun bi => by
    rcases bi with ⟨b', a'⟩
    cases b' with
    | false =>
      exact rtbc2_slice_eps (hX_tA t ht a')
    | true =>
      exact (rtbc2_slice_eps (hJC.2.1.2.1 (hX_tA t ht a'))).congr (hdX_coord a').symm
  have hY2A : AnalyticAt ℂ Y₂ 0 := AnalyticAt.pi fun bi => by
    rcases bi with ⟨b', a'⟩
    cases b' with
    | false =>
      exact rtbc2_slice_eps (hray_tA t ht a')
    | true =>
      exact (rtbc2_slice_eps (hJC.2.1.2.1 (hray_tA t ht a'))).congr (hdray_coord a').symm
  have hjet_Y : jetTruncVec (N + 1) Y₁ = jetTruncVec (N + 1) Y₂ := funext fun bi => by
    rcases bi with ⟨b', a'⟩
    cases b' with
    | false =>
      exact rtbc2_jetTrunc_xpoly N R k w' t a'
    | true =>
      change jetTrunc (N + 1) (fun ε => deriv (rtbcXpoly N R k ε w') t a') =
        jetTrunc (N + 1) (fun ε => deriv (R.lift.rayPoint ε k w') t a')
      rw [rtbc2_jetTrunc_congr (N + 1) (hdX_coord a'), rtbc2_jetTrunc_congr (N + 1) (hdray_coord a')]
      exact hjet_d1 t ht a'
  have hy0_in : R.lift.rayPoint 0 k w' t ∈ ball (0 : MPt) r_pt :=
    (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hw' ht).2
  have hX0_eq : (fun a' => Y₁ 0 (false, a')) = R.lift.rayPoint 0 k w' t := by
    show rtbcXpoly N R k 0 w' t = _
    rw [hX0 k w' hw' t ht, (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hw' ht).1]
  let F : ℂ × (Bool × Index → ℂ) → ℂ := fun q =>
    christoffelAction (R.lift.auxMetric q.1) (fun a' => q.2 (false, a'))
      (fun a' => q.2 (true, a')) (fun a' => q.2 (true, a')) m
  have hFA : AnalyticAt ℂ F (0, Y₁ 0) := by
    have hAA := hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hy0_in)
    have hAdet := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hy0_in)).1
    have hF0 := rtbc_christoffelAction_joint_analyticAt R.lift.auxMetric hAA hAdet m
      (v₀ := fun a' => Y₁ 0 (true, a'))
    rw [← hX0_eq] at hF0
    exact AnalyticAt.comp
      (g := fun p : ℂ × (MPt × MPt) => christoffelAction (R.lift.auxMetric p.1) p.2.1 p.2.2 p.2.2 m)
      (f := fun q : ℂ × (Bool × Index → ℂ) => (q.1, (fun a' => q.2 (false, a'), fun a' => q.2 (true, a'))))
      hF0 (analyticAt_fst.prod
        ((AnalyticAt.pi fun a' => AnalyticAt.comp (g := fun v : Bool × Index → ℂ => v (false, a'))
          (f := Prod.snd) ((ContinuousLinearMap.proj (false, a') : (Bool × Index → ℂ) →L[ℂ] ℂ).analyticAt _)
          analyticAt_snd).prod
         (AnalyticAt.pi fun a' => AnalyticAt.comp (g := fun v : Bool × Index → ℂ => v (true, a'))
          (f := Prod.snd) ((ContinuousLinearMap.proj (true, a') : (Bool × Index → ℂ) →L[ℂ] ℂ).analyticAt _)
          analyticAt_snd)))
  have hchr_eq : jetTrunc (N + 1) (fun ε => christoffelAction (R.lift.auxMetric ε) (rtbcXpoly N R k ε w' t)
        (deriv (rtbcXpoly N R k ε w') t) (deriv (rtbcXpoly N R k ε w') t) m) =
      jetTrunc (N + 1) (fun ε => christoffelAction (R.lift.auxMetric ε) (R.lift.rayPoint ε k w' t)
        (deriv (R.lift.rayPoint ε k w') t) (deriv (R.lift.rayPoint ε k w') t) m) :=
    C_6_jet_multivariate_comp_inner (Bool × Index) (N + 1) F Y₁ Y₂ hY1A hY2A hFA hjet_Y
  have hchr_X_A : AnalyticAt ℂ (fun ε => christoffelAction (R.lift.auxMetric ε) (rtbcXpoly N R k ε w' t)
      (deriv (rtbcXpoly N R k ε w') t) (deriv (rtbcXpoly N R k ε w') t) m) 0 :=
    AnalyticAt.comp (g := F) (f := fun ε => (ε, Y₁ ε)) hFA (analyticAt_id.prod hY1A)
  have hchr_R_A : AnalyticAt ℂ (fun ε => christoffelAction (R.lift.auxMetric ε) (R.lift.rayPoint ε k w' t)
      (deriv (R.lift.rayPoint ε k w') t) (deriv (R.lift.rayPoint ε k w') t) m) 0 := by
    have hY0 : Y₁ 0 = Y₂ 0 := funext fun bi => by
      have hr := congrArg (residue (N + 1)) (congrFun hjet_Y bi)
      change residue (N + 1) (jetTrunc (N + 1) (fun ε => Y₁ ε bi)) =
        residue (N + 1) (jetTrunc (N + 1) (fun ε => Y₂ ε bi)) at hr
      rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
    exact AnalyticAt.comp (g := F) (f := fun ε => (ε, Y₂ ε)) (hY0 ▸ hFA) (analyticAt_id.prod hY2A)
  have hd2X_A : AnalyticAt ℂ (fun ε => deriv (fun s' => deriv (fun u' => rtbcXpoly N R k ε w' u' m) s') t) 0 :=
    rtbc2_slice_eps (hJC.2.1.2.1 (hJC.2.1.2.1 (hX_tA t ht m)))
  have hd2R_A : AnalyticAt ℂ (fun ε => deriv (fun s' => deriv (fun u' => R.lift.rayPoint ε k w' u' m) s') t) 0 :=
    rtbc2_slice_eps (hJC.2.1.2.1 (hJC.2.1.2.1 (hray_tA t ht m)))
  rw [rtbc2_jetTrunc_add (N + 1) hd2X_A hchr_X_A, hjet_d2, hchr_eq,
    ← rtbc2_jetTrunc_add (N + 1) hd2R_A hchr_R_A]
  have hcongr_geod : (fun ε => deriv (fun s' => deriv (fun u' => R.lift.rayPoint ε k w' u' m) s') t +
        christoffelAction (R.lift.auxMetric ε) (R.lift.rayPoint ε k w' t)
          (deriv (R.lift.rayPoint ε k w') t) (deriv (R.lift.rayPoint ε k w') t) m) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => deriv (fun s' => deriv (R.lift.rayPoint ε k w') s' m) t +
        christoffelAction (R.lift.auxMetric ε) (R.lift.rayPoint ε k w' t)
          (deriv (R.lift.rayPoint ε k w') t) (deriv (R.lift.rayPoint ε k w') t) m :=
    hd2ray_coord.symm.mono fun ε hε => congrArg (· + christoffelAction (R.lift.auxMetric ε)
      (R.lift.rayPoint ε k w' t) (deriv (R.lift.rayPoint ε k w') t) (deriv (R.lift.rayPoint ε k w') t) m) hε
  rw [rtbc2_jetTrunc_congr (N + 1) hcongr_geod]
  exact hgeod

/-! ### Step 2a: Geodesic equations for `γ₁` and `γ₂` on `D` -/

private theorem rtbc_triple_geodesic_eqs [BundleCocHyp T_5_4_strict_ray_tractor_transport_v1] [BundleCocHyp T_5_7_strict_contact_multiplier_v1] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] [BundleCocHyp T_6_jet_multivariate_comp_inner] [BundleCocHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d ft14LightConstBundle R)
    {i j l : K5Chart} {z : P9Pt}
    (hij : z ∈ C.overlap i j) (hjl : k5Transition i j z ∈ C.overlap j l) :
    let w : ℂ → P9Pt := fun ε => ft4PolyTransition C.point ε i j z
    let c : ℂ → ℂ := fun ε => strictContactMultiplier C ε i j z
    let τ_ij : ℂ → ℂ := fun ε => rtbcTauPoly N R i j ε z
    let τ_jl : ℂ → ℂ := fun ε => rtbcTauPoly N R j l ε (w ε)
    let u : ℂ → ℂ → ℂ := fun ε θ => τ_ij ε + c ε * (θ * τ_jl ε)
    let s : ℂ → ℂ → ℂ := fun ε θ => θ * τ_jl ε
    let D : Set ℂ := {θ : ℂ | u 0 θ ∈ ball (0 : ℂ) ρ₀ ∧ s 0 θ ∈ ball (0 : ℂ) ρ₀}
    let γ₁ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R i ε z (u ε θ)
    let γ₂ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R j ε (w ε) (s ε θ)
    (∀ θ ∈ D, ∀ m : Index,
      jetTrunc (N + 1) (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m) θ') θ +
        christoffelAction (R.lift.auxMetric ε) (γ₁ ε θ)
          (fun a' => deriv (fun θ' => γ₁ ε θ' a') θ)
          (fun a' => deriv (fun θ' => γ₁ ε θ' a') θ) m) = 0) ∧
    (∀ θ ∈ D, ∀ m : Index,
      jetTrunc (N + 1) (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₂ ε θ'' m) θ') θ +
        christoffelAction (R.lift.auxMetric ε) (γ₂ ε θ)
          (fun a' => deriv (fun θ' => γ₂ ε θ' a') θ)
          (fun a' => deriv (fun θ' => γ₂ ε θ' a') θ) m) = 0) := by
  intro w c τ_ij τ_jl u s D γ₁ γ₂
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hchart_open : ∀ k : K5Chart, IsOpen (C.chart k) := fun k => by
    rw [← (hGraph.1.2.2.1 k).1]; exact (hGraph.1.2.1 k k).1
  have hres_pt := hJC.2.2.2.1 C hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  obtain ⟨hX0, hτ0, hXA, _, hdXA, hτA⟩ := rtbc_xpoly_props C d ft14LightConstBundle R hP hGraph hCan
  have hz_chi : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hij
  have hw0_eq : w 0 = k5Transition i j z := hres_pt.2 i j z hij
  have hw0_chj : k5Transition i j z ∈ C.chart j := (hGraph.1.2.1 j l).2 hjl
  have hφ_ij_A : AnalyticAt ℂ w 0 := AnalyticAt.pi fun q => by
    have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hij q
    rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact rtbc2_slice_eps hpt.1
  have hcA : AnalyticAt ℂ c 0 := rtbc2_slice_eps (C_5_7_strict_contact_multiplier_v1.1 C hGraph.1 i j hij)
  have hτijA : AnalyticAt ℂ τ_ij 0 := rtbc2_slice_eps (hτA i j 0 z hij)
  have hτjlA : AnalyticAt ℂ τ_jl 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => rtbcTauPoly N R j l p.1 p.2) (f := fun ε => (ε, w ε))
      (hw0_eq.symm ▸ hτA j l 0 _ hjl) (analyticAt_id.prod hφ_ij_A)
  have huA : ∀ θ : ℂ, AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1 p.2) (0, θ) := fun θ =>
    (AnalyticAt.comp (g := τ_ij) (f := Prod.fst) hτijA analyticAt_fst).fun_add
      ((AnalyticAt.comp (g := c) (f := Prod.fst) hcA analyticAt_fst).fun_mul
        (analyticAt_snd.fun_mul (AnalyticAt.comp (g := τ_jl) (f := Prod.fst) hτjlA analyticAt_fst)))
  have hsA : ∀ θ : ℂ, AnalyticAt ℂ (fun p : ℂ × ℂ => s p.1 p.2) (0, θ) := fun θ =>
    analyticAt_snd.fun_mul (AnalyticAt.comp (g := τ_jl) (f := Prod.fst) hτjlA analyticAt_fst)
  refine ⟨?_, ?_⟩
  · intro θ hθ m
    let G1 : ℂ × ℂ → ℂ := fun p =>
      deriv (fun s' => deriv (fun u' => rtbcXpoly N R i p.1 z u' m) s') p.2 +
        christoffelAction (R.lift.auxMetric p.1) (rtbcXpoly N R i p.1 z p.2)
          (deriv (rtbcXpoly N R i p.1 z) p.2) (deriv (rtbcXpoly N R i p.1 z) p.2) m
    have hG1A : AnalyticAt ℂ G1 (0, u 0 θ) := by
      have hX2 : AnalyticAt ℂ (fun p : ℂ × ℂ => rtbcXpoly N R i p.1 z p.2 m) (0, u 0 θ) :=
        AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 m)
          (f := fun p : ℂ × ℂ => ((p.1, z), p.2)) (hXA i 0 z hz_chi (u 0 θ) hθ.1 m)
          ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
      have hy0_in : rtbcXpoly N R i 0 z (u 0 θ) ∈ ball (0 : MPt) r_pt := by
        rw [hX0 i z hz_chi (u 0 θ) hθ.1]; exact hJC.2.2.2.2.2.2.2.1 hfit hz_chi hθ.1
      have hAA := hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hy0_in)
      have hAdet := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hy0_in)).1
      exact (hJC.2.1.2.1 (hJC.2.1.2.1 hX2)).fun_add
        (AnalyticAt.comp (g := fun q : ℂ × (MPt × MPt) => christoffelAction (R.lift.auxMetric q.1) q.2.1 q.2.2 q.2.2 m)
          (f := fun p : ℂ × ℂ => (p.1, (rtbcXpoly N R i p.1 z p.2, deriv (rtbcXpoly N R i p.1 z) p.2)))
          (rtbc_christoffelAction_joint_analyticAt R.lift.auxMetric hAA hAdet m)
          (analyticAt_fst.prod
            ((AnalyticAt.pi fun a' => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 a')
              (f := fun p : ℂ × ℂ => ((p.1, z), p.2)) (hXA i 0 z hz_chi (u 0 θ) hθ.1 a')
              ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)).prod
             (AnalyticAt.pi fun a' => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => deriv (rtbcXpoly N R i p.1.1 p.1.2) p.2 a')
              (f := fun p : ℂ × ℂ => ((p.1, z), p.2)) (hdXA i 0 z hz_chi (u 0 θ) hθ.1 a')
              ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)))))
    have hG1_u : jetTrunc (N + 1) (fun ε => G1 (ε, u ε θ)) = 0 :=
      hJC.2.1.2.2.2.2.2.2.2.2.1 (N + 1) G1 (fun ε => u ε θ) hG1A (rtbc2_slice_eps (huA θ))
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hθ.1) fun t ht =>
          rtbc_xpoly_geodesic C d ft14LightConstBundle R hP hGraph hCan hz_chi ht m)
    have hev_chain : (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m) θ') θ +
          christoffelAction (R.lift.auxMetric ε) (γ₁ ε θ)
            (fun a' => deriv (fun θ' => γ₁ ε θ' a') θ)
            (fun a' => deriv (fun θ' => γ₁ ε θ' a') θ) m) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (c ε * τ_jl ε) ^ 2 * G1 (ε, u ε θ) := by
      have hmap : AnalyticAt ℂ (fun p : ℂ × ℂ => ((p.1, z), u p.1 p.2)) (0, θ) :=
        (analyticAt_fst.prod analyticAt_const).prod (huA θ)
      have hevX : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, θ), ∀ a' : Index,
          AnalyticAt ℂ (fun s' => rtbcXpoly N R i p.1 z s' a') (u p.1 p.2) := by
        rw [Filter.eventually_all]; intro a'
        exact (hmap.continuousAt.eventually (hXA i 0 z hz_chi (u 0 θ) hθ.1 a').eventually_analyticAt).mono
          fun p hp => rtbc2_slice_snd hp
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hevX
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hδ) fun ε hε => ?_
      dsimp only
      have hd_u : ∀ θ' : ℂ, HasDerivAt (u ε) (c ε * τ_jl ε) θ' := fun θ' => by
        simpa only [one_mul, mul_assoc] using (((hasDerivAt_id' θ').mul_const (τ_jl ε)).const_mul (c ε)).const_add (τ_ij ε)
      have hd1 : ∀ θ' ∈ ball θ δ, ∀ a' : Index,
          deriv (fun θ'' => γ₁ ε θ'' a') θ' =
            (c ε * τ_jl ε) * deriv (fun s' => rtbcXpoly N R i ε z s' a') (u ε θ') := fun θ' hθ' a' => by
        have hmem : (ε, θ') ∈ ball ((0 : ℂ), θ) δ := by rw [← ball_prod_same]; exact ⟨hε, hθ'⟩
        exact (((hball hmem a').differentiableAt.hasDerivAt).comp θ' (hd_u θ')).deriv.trans (mul_comm _ _)
      have hd1_vec : (fun a' => deriv (fun θ' => γ₁ ε θ' a') θ) =
          (c ε * τ_jl ε) • deriv (rtbcXpoly N R i ε z) (u ε θ) := by
        have hmem : (ε, θ) ∈ ball ((0 : ℂ), θ) δ := by rw [← ball_prod_same]; exact ⟨hε, mem_ball_self hδ⟩
        funext a'
        rw [hd1 θ (mem_ball_self hδ) a', Pi.smul_apply, smul_eq_mul]
        congr 1
        exact (congrFun (hJC.2.1.1 fun c' => (hball hmem c').differentiableAt.hasDerivAt).deriv a').symm
      have hd2_feq : (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m) θ') =ᶠ[𝓝 θ]
          fun θ' => (c ε * τ_jl ε) * deriv (fun s' => rtbcXpoly N R i ε z s' m) (u ε θ') :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds θ hδ) fun θ' hθ' => hd1 θ' hθ' m
      have hmem0 : (ε, θ) ∈ ball ((0 : ℂ), θ) δ := by rw [← ball_prod_same]; exact ⟨hε, mem_ball_self hδ⟩
      have hd2_inner : HasDerivAt (fun θ' => deriv (fun s' => rtbcXpoly N R i ε z s' m) (u ε θ'))
          (deriv (fun s' => deriv (fun u' => rtbcXpoly N R i ε z u' m) s') (u ε θ) * (c ε * τ_jl ε)) θ :=
        ((hball hmem0 m).deriv.differentiableAt.hasDerivAt).comp θ (hd_u θ)
      have hd2 : deriv (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m) θ') θ =
          (c ε * τ_jl ε) ^ 2 * deriv (fun s' => deriv (fun u' => rtbcXpoly N R i ε z u' m) s') (u ε θ) := by
        rw [hd2_feq.deriv_eq, (hd2_inner.const_mul (c ε * τ_jl ε)).deriv]; ring
      rw [hd2, hd1_vec, rtbc_christoffelAction_smul]
      dsimp only [G1, γ₁]; ring
    have hcτ2_A : AnalyticAt ℂ (fun ε => (c ε * τ_jl ε) ^ 2) 0 := (hcA.fun_mul hτjlA).pow 2
    have hG1u_A : AnalyticAt ℂ (fun ε => G1 (ε, u ε θ)) 0 :=
      AnalyticAt.comp (g := G1) (f := fun ε => (ε, u ε θ)) hG1A (analyticAt_id.prod (rtbc2_slice_eps (huA θ)))
    rw [rtbc2_jetTrunc_congr (N + 1) hev_chain, rtbc2_jetTrunc_mul (N + 1) hcτ2_A hG1u_A, hG1_u, mul_zero]
  · intro θ hθ m
    let G2 : (ℂ × P9Pt) × ℂ → ℂ := fun p =>
      deriv (fun s' => deriv (fun u' => rtbcXpoly N R j p.1.1 p.1.2 u' m) s') p.2 +
        christoffelAction (R.lift.auxMetric p.1.1) (rtbcXpoly N R j p.1.1 p.1.2 p.2)
          (deriv (rtbcXpoly N R j p.1.1 p.1.2) p.2) (deriv (rtbcXpoly N R j p.1.1 p.1.2) p.2) m
    have hG2A : AnalyticAt ℂ G2 ((0, k5Transition i j z), s 0 θ) := by
      have hy0_in : rtbcXpoly N R j 0 (k5Transition i j z) (s 0 θ) ∈ ball (0 : MPt) r_pt := by
        rw [hX0 j _ hw0_chj (s 0 θ) hθ.2]; exact hJC.2.2.2.2.2.2.2.1 hfit hw0_chj hθ.2
      have hAA := hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hy0_in)
      have hAdet := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hy0_in)).1
      exact (hJC.2.1.2.1 (hJC.2.1.2.1 (hXA j 0 _ hw0_chj (s 0 θ) hθ.2 m))).fun_add
        (AnalyticAt.comp (g := fun q : ℂ × (MPt × MPt) => christoffelAction (R.lift.auxMetric q.1) q.2.1 q.2.2 q.2.2 m)
          (f := fun p : (ℂ × P9Pt) × ℂ => (p.1.1, (rtbcXpoly N R j p.1.1 p.1.2 p.2, deriv (rtbcXpoly N R j p.1.1 p.1.2) p.2)))
          (rtbc_christoffelAction_joint_analyticAt R.lift.auxMetric hAA hAdet m)
          ((analyticAt_fst.comp analyticAt_fst).prod
            ((AnalyticAt.pi (hXA j 0 _ hw0_chj (s 0 θ) hθ.2)).prod
             (AnalyticAt.pi (hdXA j 0 _ hw0_chj (s 0 θ) hθ.2)))))
    let G2_6 : ℂ × (Fin 6 → ℂ) → ℂ := fun q => G2 ((q.1, fun r : Fin 5 => q.2 r.castSucc), q.2 5)
    let W6 : ℂ → Fin 6 → ℂ := fun ε r => if h : r.1 < 5 then w ε ⟨r.1, h⟩ else s ε θ
    have hW6_0 : (fun r : Fin 5 => W6 0 r.castSucc) = k5Transition i j z ∧ W6 0 5 = s 0 θ :=
      ⟨funext fun r => by simp [W6, r.isLt, hw0_eq], by simp [W6]⟩
    have hG2_6A : AnalyticAt ℂ G2_6 (0, W6 0) :=
      AnalyticAt.comp (g := G2) (f := fun q : ℂ × (Fin 6 → ℂ) => ((q.1, fun r : Fin 5 => q.2 r.castSucc), q.2 5))
        (by dsimp only; rw [hW6_0.1, hW6_0.2]; exact hG2A)
        ((analyticAt_fst.prod (AnalyticAt.pi fun r : Fin 5 => AnalyticAt.comp (g := fun y : Fin 6 → ℂ => y r.castSucc)
          (f := Prod.snd) ((ContinuousLinearMap.proj r.castSucc : (Fin 6 → ℂ) →L[ℂ] ℂ).analyticAt _) analyticAt_snd)).prod
         (AnalyticAt.comp (g := fun y : Fin 6 → ℂ => y 5) (f := Prod.snd)
          ((ContinuousLinearMap.proj (5 : Fin 6) : (Fin 6 → ℂ) →L[ℂ] ℂ).analyticAt _) analyticAt_snd))
    have hW6A : ∀ r : Fin 6, AnalyticAt ℂ (fun ε => W6 ε r) 0 := fun r => by
      fin_cases r
      · exact AnalyticAt.comp (g := fun v : P9Pt => v 0) (f := w) ((ContinuousLinearMap.proj (0 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_ij_A
      · exact AnalyticAt.comp (g := fun v : P9Pt => v 1) (f := w) ((ContinuousLinearMap.proj (1 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_ij_A
      · exact AnalyticAt.comp (g := fun v : P9Pt => v 2) (f := w) ((ContinuousLinearMap.proj (2 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_ij_A
      · exact AnalyticAt.comp (g := fun v : P9Pt => v 3) (f := w) ((ContinuousLinearMap.proj (3 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_ij_A
      · exact AnalyticAt.comp (g := fun v : P9Pt => v 4) (f := w) ((ContinuousLinearMap.proj (4 : Fin 5) : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_ij_A
      · exact rtbc2_slice_eps (hsA θ)
    have hG2_nhds : ∀ᶠ y : Fin 6 → ℂ in 𝓝 (W6 0), jetTrunc (N + 1) (fun ε => G2_6 (ε, y)) = 0 := by
      have h1 : ∀ᶠ y : Fin 6 → ℂ in 𝓝 (W6 0), (fun r : Fin 5 => y r.castSucc) ∈ C.chart j :=
        (continuous_pi fun r : Fin 5 => continuous_apply r.castSucc).continuousAt.eventually
          ((hchart_open j).mem_nhds (by show (fun r : Fin 5 => W6 0 r.castSucc) ∈ C.chart j; rw [hW6_0.1]; exact hw0_chj))
      have h2 : ∀ᶠ y : Fin 6 → ℂ in 𝓝 (W6 0), y 5 ∈ ball (0 : ℂ) ρ₀ :=
        (continuous_apply (5 : Fin 6)).continuousAt.eventually
          (isOpen_ball.mem_nhds (by show W6 0 5 ∈ ball (0 : ℂ) ρ₀; rw [hW6_0.2]; exact hθ.2))
      filter_upwards [h1, h2] with y hy1 hy2
      exact rtbc_xpoly_geodesic C d ft14LightConstBundle R hP hGraph hCan hy1 hy2 m
    have hG2_ws : jetTrunc (N + 1) (fun ε => G2 ((ε, w ε), s ε θ)) = 0 := by
      have h0 := hJC.2.1.2.2.2.2.2.2.2.1 (N + 1) G2_6 W6 hG2_6A hW6A hG2_nhds
      have heq : (fun ε => G2_6 (ε, W6 ε)) = fun ε => G2 ((ε, w ε), s ε θ) := funext fun ε => by
        have hw_eq : (fun r : Fin 5 => W6 ε r.castSucc) = w ε := funext fun r => by simp [W6, r.isLt]
        have hs_eq : W6 ε 5 = s ε θ := by simp [W6]
        dsimp only [G2_6]; rw [hw_eq, hs_eq]
      rwa [heq] at h0
    have hev_chain : (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₂ ε θ'' m) θ') θ +
          christoffelAction (R.lift.auxMetric ε) (γ₂ ε θ)
            (fun a' => deriv (fun θ' => γ₂ ε θ' a') θ)
            (fun a' => deriv (fun θ' => γ₂ ε θ' a') θ) m) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => τ_jl ε ^ 2 * G2 ((ε, w ε), s ε θ) := by
      have hmap : AnalyticAt ℂ (fun p : ℂ × ℂ => ((p.1, w p.1), s p.1 p.2)) (0, θ) :=
        (analyticAt_fst.prod (AnalyticAt.comp (g := w) (f := Prod.fst) hφ_ij_A analyticAt_fst)).prod (hsA θ)
      have hevX : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, θ), ∀ a' : Index,
          AnalyticAt ℂ (fun s' => rtbcXpoly N R j p.1 (w p.1) s' a') (s p.1 p.2) := by
        rw [Filter.eventually_all]; intro a'
        exact (hmap.continuousAt.eventually (hw0_eq.symm ▸ hXA j 0 _ hw0_chj (s 0 θ) hθ.2 a').eventually_analyticAt).mono
          fun p hp => rtbc2_slice_snd hp
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hevX
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hδ) fun ε hε => ?_
      dsimp only
      have hd_s : ∀ θ' : ℂ, HasDerivAt (s ε) (τ_jl ε) θ' := fun θ' => by
        simpa only [one_mul] using (hasDerivAt_id' θ').mul_const (τ_jl ε)
      have hd1 : ∀ θ' ∈ ball θ δ, ∀ a' : Index,
          deriv (fun θ'' => γ₂ ε θ'' a') θ' =
            τ_jl ε * deriv (fun s' => rtbcXpoly N R j ε (w ε) s' a') (s ε θ') := fun θ' hθ' a' => by
        have hmem : (ε, θ') ∈ ball ((0 : ℂ), θ) δ := by rw [← ball_prod_same]; exact ⟨hε, hθ'⟩
        exact (((hball hmem a').differentiableAt.hasDerivAt).comp θ' (hd_s θ')).deriv.trans (mul_comm _ _)
      have hd1_vec : (fun a' => deriv (fun θ' => γ₂ ε θ' a') θ) =
          τ_jl ε • deriv (rtbcXpoly N R j ε (w ε)) (s ε θ) := by
        have hmem : (ε, θ) ∈ ball ((0 : ℂ), θ) δ := by rw [← ball_prod_same]; exact ⟨hε, mem_ball_self hδ⟩
        funext a'
        rw [hd1 θ (mem_ball_self hδ) a', Pi.smul_apply, smul_eq_mul]
        congr 1
        exact (congrFun (hJC.2.1.1 fun c' => (hball hmem c').differentiableAt.hasDerivAt).deriv a').symm
      have hd2_feq : (fun θ' => deriv (fun θ'' => γ₂ ε θ'' m) θ') =ᶠ[𝓝 θ]
          fun θ' => τ_jl ε * deriv (fun s' => rtbcXpoly N R j ε (w ε) s' m) (s ε θ') :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds θ hδ) fun θ' hθ' => hd1 θ' hθ' m
      have hmem0 : (ε, θ) ∈ ball ((0 : ℂ), θ) δ := by rw [← ball_prod_same]; exact ⟨hε, mem_ball_self hδ⟩
      have hd2_inner : HasDerivAt (fun θ' => deriv (fun s' => rtbcXpoly N R j ε (w ε) s' m) (s ε θ'))
          (deriv (fun s' => deriv (fun u' => rtbcXpoly N R j ε (w ε) u' m) s') (s ε θ) * τ_jl ε) θ :=
        ((hball hmem0 m).deriv.differentiableAt.hasDerivAt).comp θ (hd_s θ)
      have hd2 : deriv (fun θ' => deriv (fun θ'' => γ₂ ε θ'' m) θ') θ =
          τ_jl ε ^ 2 * deriv (fun s' => deriv (fun u' => rtbcXpoly N R j ε (w ε) u' m) s') (s ε θ) := by
        rw [hd2_feq.deriv_eq, (hd2_inner.const_mul (τ_jl ε)).deriv]; ring
      rw [hd2, hd1_vec, rtbc_christoffelAction_smul]
      dsimp only [G2, γ₂]; ring
    have hτ2_A : AnalyticAt ℂ (fun ε => τ_jl ε ^ 2) 0 := hτjlA.pow 2
    have hG2ws_A : AnalyticAt ℂ (fun ε => G2 ((ε, w ε), s ε θ)) 0 :=
      AnalyticAt.comp (g := G2) (f := fun ε => ((ε, w ε), s ε θ)) (hw0_eq.symm ▸ hG2A)
        ((analyticAt_id.prod hφ_ij_A).prod (rtbc2_slice_eps (hsA θ)))
    rw [rtbc2_jetTrunc_congr (N + 1) hev_chain, rtbc2_jetTrunc_mul (N + 1) hτ2_A hG2ws_A, hG2_ws, mul_zero]

/-! ### Step 2b: Initial position & velocity matching at `θ = 0` -/

private theorem rtbc_triple_init_match [BundleCocHyp T_5_7_strict_contact_multiplier_v1] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] [BundleCocHyp T_6_jet_multivariate_comp_inner] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCG : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i))
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d ft14LightConstBundle R)
    {i j l : K5Chart} {z : P9Pt}
    (hij : z ∈ C.overlap i j) (hjl : k5Transition i j z ∈ C.overlap j l) :
    let w : ℂ → P9Pt := fun ε => ft4PolyTransition C.point ε i j z
    let c : ℂ → ℂ := fun ε => strictContactMultiplier C ε i j z
    let τ_ij : ℂ → ℂ := fun ε => rtbcTauPoly N R i j ε z
    let τ_jl : ℂ → ℂ := fun ε => rtbcTauPoly N R j l ε (w ε)
    let u : ℂ → ℂ → ℂ := fun ε θ => τ_ij ε + c ε * (θ * τ_jl ε)
    let s : ℂ → ℂ → ℂ := fun ε θ => θ * τ_jl ε
    let γ₁ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R i ε z (u ε θ)
    let γ₂ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R j ε (w ε) (s ε θ)
    (∀ m : Index, jetTrunc (N + 1) (fun ε => γ₁ ε 0 m) = jetTrunc (N + 1) (fun ε => γ₂ ε 0 m)) ∧
    (∀ m : Index, jetTrunc (N + 1) (fun ε => deriv (fun θ' => γ₁ ε θ' m) 0) =
      jetTrunc (N + 1) (fun ε => deriv (fun θ' => γ₂ ε θ' m) 0)) := by
  intro w c τ_ij τ_jl u s γ₁ γ₂
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hchart_open : ∀ k : K5Chart, IsOpen (C.chart k) := fun k => by
    rw [← (hGraph.1.2.2.1 k).1]; exact (hGraph.1.2.1 k k).1
  have hres_pt := hJC.2.2.2.1 C hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  obtain ⟨_, hτ0, hXA, _, _, hτA⟩ := rtbc_xpoly_props C d ft14LightConstBundle R hP hGraph hCan
  have hz_chi : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hij
  have hw0_eq : w 0 = k5Transition i j z := hres_pt.2 i j z hij
  have hw0_chj : k5Transition i j z ∈ C.chart j := (hGraph.1.2.1 j l).2 hjl
  have hφ_ij_A : AnalyticAt ℂ w 0 := AnalyticAt.pi fun q => by
    have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hij q
    rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact rtbc2_slice_eps hpt.1
  have hcA : AnalyticAt ℂ c 0 := rtbc2_slice_eps (C_5_7_strict_contact_multiplier_v1.1 C hGraph.1 i j hij)
  have hτijA : AnalyticAt ℂ τ_ij 0 := rtbc2_slice_eps (hτA i j 0 z hij)
  have hτjlA : AnalyticAt ℂ τ_jl 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => rtbcTauPoly N R j l p.1 p.2) (f := fun ε => (ε, w ε))
      (hw0_eq.symm ▸ hτA j l 0 _ hjl) (analyticAt_id.prod hφ_ij_A)
  have hτij0 : τ_ij 0 = ft2HitTime i j z := hτ0 i j z hij
  have hτij0_in : τ_ij 0 ∈ ball (0 : ℂ) ρ₀ := by rw [hτij0, mem_ball_zero_iff]; exact hfit.2.2 i j z hij
  have hτij_rayA : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hij).1
  have hτ0_eq : R.lift.hitTime 0 i j z = τ_ij 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hij).trans hτij0.symm
  have hw_base : w 0 ∈ readoutRayBase C R j := by
    right; rw [Set.mem_iUnion]; refine ⟨i, z, hij, ?_⟩
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl
  refine ⟨?_, ?_⟩
  · intro m
    have hray_i_A : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 m) (0, τ_ij 0) :=
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_chi) (τ_ij 0) (by rw [hCan.2.2.1]; exact hτij0_in)).1 m
    have hXi_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => rtbcXpoly N R i p.1 z p.2 m) (0, t) :=
      fun t ht => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 m)
        (f := fun p : ℂ × ℂ => ((p.1, z), p.2)) (hXA i 0 z hz_chi t ht m)
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
    have h1 : jetTrunc (N + 1) (fun ε => γ₁ ε 0 m) =
        jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) m) := by
      have hu0 : ∀ ε, u ε 0 = τ_ij ε := fun ε => by simp [u]
      have h1a : jetTrunc (N + 1) (fun ε => rtbcXpoly N R i ε z (τ_ij ε) m) =
          jetTrunc (N + 1) (fun ε => rtbcXpoly N R i ε z (R.lift.hitTime ε i j z) m) :=
        C_6_jet_multivariate_comp_inner (Fin 1) (N + 1)
          (fun q : ℂ × (Fin 1 → ℂ) => rtbcXpoly N R i q.1 z (q.2 0) m)
          (fun ε _ => τ_ij ε) (fun ε _ => R.lift.hitTime ε i j z)
          (AnalyticAt.pi fun _ => hτijA) (AnalyticAt.pi fun _ => hτij_rayA)
          (AnalyticAt.comp (g := fun p : ℂ × ℂ => rtbcXpoly N R i p.1 z p.2 m)
            (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0)) (hXi_2A _ hτij0_in)
            (analyticAt_fst.prod (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
              ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _) analyticAt_snd)))
          (funext fun _ => rtbc2_jetTrunc_taupoly N R i j z)
      have h1b : jetTrunc (N + 1) (fun ε => rtbcXpoly N R i ε z (R.lift.hitTime ε i j z) m) =
          jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) m) :=
        rtbc2_jetTrunc_eq_of_comp_eq (N + 1)
          (F₁ := fun p => rtbcXpoly N R i p.1 z p.2 m) (F₂ := fun p => R.lift.rayPoint p.1 i z p.2 m)
          (by show AnalyticAt ℂ (fun p : ℂ × ℂ => rtbcXpoly N R i p.1 z p.2 m) (0, R.lift.hitTime 0 i j z)
              rw [hτ0_eq]; exact hXi_2A _ hτij0_in)
          (by show AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 m) (0, R.lift.hitTime 0 i j z)
              rw [hτ0_eq]; exact hray_i_A)
          hτij_rayA
          (Filter.eventually_of_mem
            (isOpen_ball.mem_nhds (by show R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀; rw [hτ0_eq]; exact hτij0_in))
            fun t _ => rtbc2_jetTrunc_xpoly N R i z t m)
      change jetTrunc (N + 1) (fun ε => rtbcXpoly N R i ε z (u ε 0) m) = _
      simp_rw [hu0]; exact h1a.trans h1b
    have h2 : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i j z) m) =
        jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε j (w ε) 0 m) := by
      have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hij).2.2.2.2.1 m
      simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at hL; exact hL
    have h3 : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε j (w ε) 0 m) =
        jetTrunc (N + 1) (fun ε => γ₂ ε 0 m) := by
      have hRj0A : AnalyticAt ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 j p.2 0 m) (0, w 0) :=
        AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2 m)
          (f := fun p : ℂ × P9Pt => (p.1, p.2, (0 : ℂ)))
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j (w 0) hw_base).1 m)
          (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
      have hXj0A : AnalyticAt ℂ (fun p : ℂ × P9Pt => rtbcXpoly N R j p.1 p.2 0 m) (0, w 0) :=
        AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R j p.1.1 p.1.2 p.2 m)
          (f := fun p : ℂ × P9Pt => (p, (0 : ℂ)))
          (hw0_eq.symm ▸ hXA j 0 _ hw0_chj 0 (mem_ball_self hρ₀) m) (analyticAt_id.prod analyticAt_const)
      have h0 := rtbc2_jetTrunc_eq_of_comp_pi_eq (N + 1)
        (F₁ := fun p : ℂ × P9Pt => R.lift.rayPoint p.1 j p.2 0 m)
        (F₂ := fun p : ℂ × P9Pt => rtbcXpoly N R j p.1 p.2 0 m)
        hRj0A hXj0A
        (fun r => AnalyticAt.comp (g := fun v : P9Pt => v r) (f := w)
          ((ContinuousLinearMap.proj r : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_ij_A)
        (Filter.eventually_of_mem ((hchart_open j).mem_nhds (hw0_eq.symm ▸ hw0_chj)) fun v _ =>
          (rtbc2_jetTrunc_xpoly N R j v 0 m).symm)
      have hs0 : ∀ ε, s ε 0 = 0 := fun ε => by simp [s]
      change _ = jetTrunc (N + 1) (fun ε => rtbcXpoly N R j ε (w ε) (s ε 0) m)
      simp_rw [hs0]; exact h0
    exact h1.trans (h2.trans h3)
  · intro m
    have hXi_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => rtbcXpoly N R i p.1 z p.2 m) (0, t) :=
      fun t ht => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 m)
        (f := fun p : ℂ × ℂ => ((p.1, z), p.2)) (hXA i 0 z hz_chi t ht m)
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
    have hdγ1_ev : (fun ε => deriv (fun θ' => γ₁ ε θ' m) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (c ε * τ_jl ε) * deriv (fun s' => rtbcXpoly N R i ε z s' m) (τ_ij ε) := by
      have hev := (analyticAt_id.prod hτijA).continuousAt.eventually (hXi_2A _ hτij0_in).eventually_analyticAt
      refine hev.mono fun ε hε => ?_
      dsimp only [γ₁, id] at hε ⊢
      have hd_u : HasDerivAt (u ε) (c ε * τ_jl ε) 0 := by
        simpa only [one_mul, mul_assoc] using (((hasDerivAt_id' (0 : ℂ)).mul_const (τ_jl ε)).const_mul (c ε)).const_add (τ_ij ε)
      have hu0 : u ε 0 = τ_ij ε := by simp [u]
      have hcomp := ((rtbc2_slice_snd (hu0.symm ▸ hε)).differentiableAt.hasDerivAt).comp (0 : ℂ) hd_u
      change deriv ((fun s' => rtbcXpoly N R i ε z s' m) ∘ u ε) 0 = _
      rw [hcomp.deriv, hu0]; ring
    have hdγ2_ev : (fun ε => deriv (fun θ' => γ₂ ε θ' m) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => τ_jl ε * deriv (fun s' => rtbcXpoly N R j ε (w ε) s' m) 0 := by
      have hmap : AnalyticAt ℂ (fun ε => ((ε, w ε), (0 : ℂ))) 0 :=
        (analyticAt_id.prod hφ_ij_A).prod analyticAt_const
      have hev := hmap.continuousAt.eventually (hw0_eq.symm ▸ hXA j 0 _ hw0_chj 0 (mem_ball_self hρ₀) m).eventually_analyticAt
      refine hev.mono fun ε hε => ?_
      dsimp only [γ₂, id] at hε ⊢
      have hd_s : HasDerivAt (s ε) (τ_jl ε) 0 := by simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const (τ_jl ε)
      have hs0 : s ε 0 = 0 := by simp [s]
      have hcomp := ((rtbc2_slice_snd (hs0.symm ▸ hε)).differentiableAt.hasDerivAt).comp (0 : ℂ) hd_s
      change deriv ((fun s' => rtbcXpoly N R j ε (w ε) s' m) ∘ s ε) 0 = _
      rw [hcomp.deriv, hs0]; ring
    have hvi_eq : jetTrunc (N + 1) (fun ε => deriv (fun s' => rtbcXpoly N R i ε z s' m) (τ_ij ε)) =
        jetTrunc (N + 1) (fun ε => deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) m) := by
      have hray_tA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a' : Index,
          AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 a') (0, t) := fun t ht a' =>
        (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_chi) t (by rw [hCan.2.2.1]; exact ht)).1 a'
      have h1a : jetTrunc (N + 1) (fun ε => deriv (fun s' => rtbcXpoly N R i ε z s' m) (τ_ij ε)) =
          jetTrunc (N + 1) (fun ε => deriv (fun s' => rtbcXpoly N R i ε z s' m) (R.lift.hitTime ε i j z)) :=
        C_6_jet_multivariate_comp_inner (Fin 1) (N + 1)
          (fun q : ℂ × (Fin 1 → ℂ) => deriv (fun s' => rtbcXpoly N R i q.1 z s' m) (q.2 0))
          (fun ε _ => τ_ij ε) (fun ε _ => R.lift.hitTime ε i j z)
          (AnalyticAt.pi fun _ => hτijA) (AnalyticAt.pi fun _ => hτij_rayA)
          (AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun s' => rtbcXpoly N R i p.1 z s' m) p.2)
            (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0)) (hJC.2.1.2.1 (hXi_2A _ hτij0_in))
            (analyticAt_fst.prod (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
              ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _) analyticAt_snd)))
          (funext fun _ => rtbc2_jetTrunc_taupoly N R i j z)
      have h1b : jetTrunc (N + 1) (fun ε => deriv (fun s' => rtbcXpoly N R i ε z s' m) (R.lift.hitTime ε i j z)) =
          jetTrunc (N + 1) (fun ε => deriv (fun s' => R.lift.rayPoint ε i z s' m) (R.lift.hitTime ε i j z)) :=
        rtbc2_jetTrunc_eq_of_comp_eq (N + 1)
          (F₁ := fun p => deriv (fun s' => rtbcXpoly N R i p.1 z s' m) p.2)
          (F₂ := fun p => deriv (fun s' => R.lift.rayPoint p.1 i z s' m) p.2)
          (by show AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (fun s' => rtbcXpoly N R i p.1 z s' m) p.2) (0, R.lift.hitTime 0 i j z)
              rw [hτ0_eq]; exact hJC.2.1.2.1 (hXi_2A _ hτij0_in))
          (by show AnalyticAt ℂ (fun p : ℂ × ℂ => deriv (fun s' => R.lift.rayPoint p.1 i z s' m) p.2) (0, R.lift.hitTime 0 i j z)
              rw [hτ0_eq]; exact hJC.2.1.2.1 (hray_tA _ hτij0_in m))
          hτij_rayA
          (Filter.eventually_of_mem
            (isOpen_ball.mem_nhds (by show R.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀; rw [hτ0_eq]; exact hτij0_in))
            fun t ht =>
            hJC.2.1.2.2.2.1 (N + 1) (F := fun p : ℂ × ℂ => rtbcXpoly N R i p.1 z p.2 m)
              (G := fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 m) (hXi_2A t ht) (hray_tA t ht m)
              (Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun u' _ => rtbc2_jetTrunc_xpoly N R i z u' m))
      have h1c : (fun ε => deriv (fun s' => R.lift.rayPoint ε i z s' m) (R.lift.hitTime ε i j z)) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) m := by
        have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c' : Index,
            AnalyticAt ℂ (fun s' => R.lift.rayPoint ε i z s' c') (R.lift.hitTime ε i j z) := by
          rw [Filter.eventually_all]; intro c'
          exact ((continuousAt_id.prodMk hτij_rayA.continuousAt).eventually
            (hτ0_eq.symm ▸ hray_tA _ hτij0_in c').eventually_analyticAt).mono fun ε hε => rtbc2_slice_snd hε
        exact hev.mono fun ε hε => (congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv m).symm
      exact h1a.trans (h1b.trans (rtbc2_jetTrunc_congr (N + 1) h1c))
    have hvj_eq : jetTrunc (N + 1) (fun ε => deriv (fun s' => rtbcXpoly N R j ε (w ε) s' m) 0) =
        jetTrunc (N + 1) (fun ε => deriv (R.lift.rayPoint ε j (w ε)) 0 m) := by
      have hR3j : ∀ c' : Index, AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => R.lift.rayPoint p.1.1 j p.1.2 p.2 c')
          ((0, w 0), 0) := fun c' =>
        AnalyticAt.comp (g := fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 j v.2.1 v.2.2 c')
          (f := fun p : (ℂ × P9Pt) × ℂ => (p.1.1, p.1.2, p.2))
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j (w 0) hw_base).1 c')
          ((analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
      have hdRjA : AnalyticAt ℂ (fun p : ℂ × P9Pt => deriv (fun s' => R.lift.rayPoint p.1 j p.2 s' m) 0) (0, w 0) :=
        AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => deriv (fun s' => R.lift.rayPoint p.1.1 j p.1.2 s' m) p.2)
          (f := fun p : ℂ × P9Pt => (p, (0 : ℂ))) (hJC.2.1.2.1 (hR3j m)) (analyticAt_id.prod analyticAt_const)
      have hdXjA : AnalyticAt ℂ (fun p : ℂ × P9Pt => deriv (fun s' => rtbcXpoly N R j p.1 p.2 s' m) 0) (0, w 0) :=
        AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => deriv (fun s' => rtbcXpoly N R j p.1.1 p.1.2 s' m) p.2)
          (f := fun p : ℂ × P9Pt => (p, (0 : ℂ)))
          (hJC.2.1.2.1 (hw0_eq.symm ▸ hXA j 0 _ hw0_chj 0 (mem_ball_self hρ₀) m)) (analyticAt_id.prod analyticAt_const)
      have h0 := rtbc2_jetTrunc_eq_of_comp_pi_eq (N + 1)
        (F₁ := fun p : ℂ × P9Pt => deriv (fun s' => rtbcXpoly N R j p.1 p.2 s' m) 0)
        (F₂ := fun p : ℂ × P9Pt => deriv (fun s' => R.lift.rayPoint p.1 j p.2 s' m) 0)
        hdXjA hdRjA
        (fun r => AnalyticAt.comp (g := fun v : P9Pt => v r) (f := w)
          ((ContinuousLinearMap.proj r : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_ij_A)
        (Filter.eventually_of_mem ((hchart_open j).mem_nhds (hw0_eq.symm ▸ hw0_chj)) fun v hv_ch =>
          hJC.2.1.2.2.2.1 (N + 1) (F := fun p : ℂ × ℂ => rtbcXpoly N R j p.1 v p.2 m)
            (G := fun p : ℂ × ℂ => R.lift.rayPoint p.1 j v p.2 m)
            (AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R j p.1.1 p.1.2 p.2 m)
              (f := fun p : ℂ × ℂ => ((p.1, v), p.2)) (hXA j 0 v hv_ch 0 (mem_ball_self hρ₀) m)
              ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd))
            ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 j v (Or.inl hv_ch) 0 (by rw [hCan.2.2.1]; exact mem_ball_self hρ₀)).1 m)
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun u' _ => rtbc2_jetTrunc_xpoly N R j v u' m))
      have hcoord : (fun ε => deriv (fun s' => R.lift.rayPoint ε j (w ε) s' m) 0) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => deriv (R.lift.rayPoint ε j (w ε)) 0 m := by
        have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c' : Index, AnalyticAt ℂ (fun s' => R.lift.rayPoint ε j (w ε) s' c') 0 := by
          rw [Filter.eventually_all]; intro c'
          exact (((continuousAt_id.prodMk hφ_ij_A.continuousAt).prodMk
            (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
            (hR3j c').eventually_analyticAt).mono fun ε hε => rtbc2_slice_snd hε
        exact hev.mono fun ε hε => (congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv m).symm
      exact h0.trans (rtbc2_jetTrunc_congr (N + 1) hcoord)
    have hscale := C_5_7_strict_contact_multiplier_v1.2.2.2.1 C C.density d hP hGraph hCG R hCan hij m
    have hXi_dA : AnalyticAt ℂ (fun ε => deriv (fun s' => rtbcXpoly N R i ε z s' m) (τ_ij ε)) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun s' => rtbcXpoly N R i p.1 z s' m) p.2)
        (f := fun ε => (ε, τ_ij ε)) (hJC.2.1.2.1 (hXi_2A _ hτij0_in)) (analyticAt_id.prod hτijA)
    have hXj_dA : AnalyticAt ℂ (fun ε => deriv (fun s' => rtbcXpoly N R j ε (w ε) s' m) 0) 0 :=
      AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => deriv (fun s' => rtbcXpoly N R j p.1.1 p.1.2 s' m) p.2)
        (f := fun ε => ((ε, w ε), (0 : ℂ)))
        (hJC.2.1.2.1 (hw0_eq.symm ▸ hXA j 0 _ hw0_chj 0 (mem_ball_self hρ₀) m))
        ((analyticAt_id.prod hφ_ij_A).prod analyticAt_const)
    have hvi_A : AnalyticAt ℂ (fun ε => deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) m) 0 := by
      have hray_tA : ∀ c' : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 c') (0, τ_ij 0) :=
        fun c' => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_chi) (τ_ij 0) (by rw [hCan.2.2.1]; exact hτij0_in)).1 c'
      refine (AnalyticAt.comp (g := fun p : ℂ × ℂ => deriv (fun s' => R.lift.rayPoint p.1 i z s' m) p.2)
        (f := fun ε => (ε, R.lift.hitTime ε i j z)) (hτ0_eq.symm ▸ hJC.2.1.2.1 (hray_tA m))
        (analyticAt_id.prod hτij_rayA)).congr ?_
      have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c' : Index, AnalyticAt ℂ (fun s' => R.lift.rayPoint ε i z s' c') (R.lift.hitTime ε i j z) := by
        rw [Filter.eventually_all]; intro c'
        exact ((continuousAt_id.prodMk hτij_rayA.continuousAt).eventually
          (hτ0_eq.symm ▸ hray_tA c').eventually_analyticAt).mono fun ε hε => rtbc2_slice_snd hε
      exact hev.mono fun ε hε => (congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv m).symm
    rw [rtbc2_jetTrunc_congr (N + 1) hdγ1_ev, rtbc2_jetTrunc_congr (N + 1) hdγ2_ev,
      rtbc2_jetTrunc_mul (N + 1) (hcA.fun_mul hτjlA) hXi_dA,
      rtbc2_jetTrunc_mul (N + 1) hcA hτjlA,
      rtbc2_jetTrunc_mul (N + 1) hτjlA hXj_dA,
      hvi_eq, hvj_eq, hscale,
      rtbc2_jetTrunc_mul (N + 1) hcA hvi_A]
    ring

/-! ### Step 2c: Order-by-order geodesic matching on open convex `D` -/

private theorem rtbc_triple_match_on_D [BundleCocHyp T_5_4_strict_ray_tractor_transport_v1] [BundleCocHyp T_5_7_strict_contact_multiplier_v1] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] [BundleCocHyp T_6_jet_multivariate_comp_inner] [BundleCocHyp T_6_jet_trunc_residue] [BundleCocHyp T_5_flat_charts_cocycle] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCG : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i))
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d ft14LightConstBundle R)
    {i j l : K5Chart} {z : P9Pt}
    (hij : z ∈ C.overlap i j) (hil : z ∈ C.overlap i l)
    (hjl : k5Transition i j z ∈ C.overlap j l) :
    let w : ℂ → P9Pt := fun ε => ft4PolyTransition C.point ε i j z
    let c : ℂ → ℂ := fun ε => strictContactMultiplier C ε i j z
    let τ_ij : ℂ → ℂ := fun ε => rtbcTauPoly N R i j ε z
    let τ_jl : ℂ → ℂ := fun ε => rtbcTauPoly N R j l ε (w ε)
    let u : ℂ → ℂ → ℂ := fun ε θ => τ_ij ε + c ε * (θ * τ_jl ε)
    let s : ℂ → ℂ → ℂ := fun ε θ => θ * τ_jl ε
    let D : Set ℂ := {θ : ℂ | u 0 θ ∈ ball (0 : ℂ) ρ₀ ∧ s 0 θ ∈ ball (0 : ℂ) ρ₀}
    let γ₁ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R i ε z (u ε θ)
    let γ₂ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R j ε (w ε) (s ε θ)
    IsOpen D ∧ Convex ℝ D ∧ (0 : ℂ) ∈ D ∧ (1 : ℂ) ∈ D ∧
    (∀ θ ∈ D, ∀ m : Index, jetTrunc (N + 1) (fun ε => γ₁ ε θ m) = jetTrunc (N + 1) (fun ε => γ₂ ε θ m)) ∧
    (∀ θ ∈ D, ∀ m : Index,
      jetTrunc (N + 1) (fun ε => deriv (fun θ' => γ₁ ε θ' m) θ) =
        jetTrunc (N + 1) (fun ε => deriv (fun θ' => γ₂ ε θ' m) θ)) := by
  intro w c τ_ij τ_jl u s D γ₁ γ₂
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hres_pt := hJC.2.2.2.1 C hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  obtain ⟨hX0, hτ0, hXA, _, _, hτA⟩ := rtbc_xpoly_props C d ft14LightConstBundle R hP hGraph hCan
  obtain ⟨hγ1_geod, hγ2_geod⟩ := rtbc_triple_geodesic_eqs C d R hP hGraph hCan hij hjl
  obtain ⟨hγ_init_pos, hγ_init_vel⟩ := rtbc_triple_init_match C d R hP hGraph hCG hCan hij hjl
  have hz_chi : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hij
  have hw0_eq : w 0 = k5Transition i j z := hres_pt.2 i j z hij
  have hw0_chj : k5Transition i j z ∈ C.chart j := (hGraph.1.2.1 j l).2 hjl
  have hφ_ij_A : AnalyticAt ℂ w 0 := AnalyticAt.pi fun q => by
    have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hij q
    rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact rtbc2_slice_eps hpt.1
  have hcA : AnalyticAt ℂ c 0 := rtbc2_slice_eps (C_5_7_strict_contact_multiplier_v1.1 C hGraph.1 i j hij)
  have hc0 : c 0 = k5Multiplier i j z :=
    C_5_7_strict_contact_multiplier_v1.2.1 C hGraph.1 i j hij (hres_pt.1 i j z hij) (hres_pt.2 i j)
  have hτijA : AnalyticAt ℂ τ_ij 0 := rtbc2_slice_eps (hτA i j 0 z hij)
  have hτjlA : AnalyticAt ℂ τ_jl 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => rtbcTauPoly N R j l p.1 p.2) (f := fun ε => (ε, w ε))
      (hw0_eq.symm ▸ hτA j l 0 _ hjl) (analyticAt_id.prod hφ_ij_A)
  have hτij0 : τ_ij 0 = ft2HitTime i j z := hτ0 i j z hij
  have hτjl0 : τ_jl 0 = ft2HitTime j l (k5Transition i j z) := by
    dsimp only [τ_jl]; rw [hw0_eq]; exact hτ0 j l _ hjl
  have hτij0_in : τ_ij 0 ∈ ball (0 : ℂ) ρ₀ := by rw [hτij0, mem_ball_zero_iff]; exact hfit.2.2 i j z hij
  have hτjl0_in : τ_jl 0 ∈ ball (0 : ℂ) ρ₀ := by rw [hτjl0, mem_ball_zero_iff]; exact hfit.2.2 j l _ hjl
  have hD_open : IsOpen D :=
    (isOpen_ball.preimage (continuous_const.add (continuous_const.mul (continuous_id.mul continuous_const)))).inter
    (isOpen_ball.preimage (continuous_id.mul continuous_const))
  have hD_conv : Convex ℝ D := by
    intro θ₁ hθ₁ θ₂ hθ₂ α β hα hβ hαβ
    have hu_aff : u 0 (α • θ₁ + β • θ₂) = α • u 0 θ₁ + β • u 0 θ₂ := by
      simp only [u, Complex.real_smul]
      have h1 : (α : ℂ) + (β : ℂ) = 1 := by exact_mod_cast hαβ
      linear_combination (τ_ij 0) * h1.symm
    have hs_aff : s 0 (α • θ₁ + β • θ₂) = α • s 0 θ₁ + β • s 0 θ₂ := by
      simp only [s, Complex.real_smul]; ring
    exact ⟨hu_aff.symm ▸ convex_ball (0 : ℂ) ρ₀ hθ₁.1 hθ₂.1 hα hβ hαβ,
           hs_aff.symm ▸ convex_ball (0 : ℂ) ρ₀ hθ₁.2 hθ₂.2 hα hβ hαβ⟩
  have h0D : (0 : ℂ) ∈ D := by
    refine ⟨?_, ?_⟩
    · simp only [u, zero_mul, mul_zero, add_zero]; exact hτij0_in
    · simp only [s, zero_mul]; exact mem_ball_self hρ₀
  have h1D : (1 : ℂ) ∈ D := by
    have hu1 : u 0 1 = ft2HitTime i l z := by
      simp only [u, one_mul, hτij0, hc0, hτjl0]
      exact (rtbc_flat_hitTime_cocycle C d ft14LightConstBundle R hP hGraph hCan hij hil hjl).symm
    refine ⟨?_, ?_⟩
    · rw [hu1, mem_ball_zero_iff]; exact hfit.2.2 i l z hil
    · simp only [s, one_mul]; exact hτjl0_in
  have huA : ∀ θ : ℂ, AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1 p.2) (0, θ) := fun θ =>
    (AnalyticAt.comp (g := τ_ij) (f := Prod.fst) hτijA analyticAt_fst).fun_add
      ((AnalyticAt.comp (g := c) (f := Prod.fst) hcA analyticAt_fst).fun_mul
        (analyticAt_snd.fun_mul (AnalyticAt.comp (g := τ_jl) (f := Prod.fst) hτjlA analyticAt_fst)))
  have hsA : ∀ θ : ℂ, AnalyticAt ℂ (fun p : ℂ × ℂ => s p.1 p.2) (0, θ) := fun θ =>
    analyticAt_snd.fun_mul (AnalyticAt.comp (g := τ_jl) (f := Prod.fst) hτjlA analyticAt_fst)
  have hγ1A : ∀ θ ∈ D, ∀ m : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => γ₁ p.1 p.2 m) (0, θ) :=
    fun θ hθ m => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 m)
      (f := fun p : ℂ × ℂ => ((p.1, z), u p.1 p.2)) (hXA i 0 z hz_chi (u 0 θ) hθ.1 m)
      ((analyticAt_fst.prod analyticAt_const).prod (huA θ))
  have hγ2A : ∀ θ ∈ D, ∀ m : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => γ₂ p.1 p.2 m) (0, θ) :=
    fun θ hθ m => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R j p.1.1 p.1.2 p.2 m)
      (f := fun p : ℂ × ℂ => ((p.1, w p.1), s p.1 p.2)) (hw0_eq.symm ▸ hXA j 0 _ hw0_chj (s 0 θ) hθ.2 m)
      ((analyticAt_fst.prod (AnalyticAt.comp (g := w) (f := Prod.fst) hφ_ij_A analyticAt_fst)).prod (hsA θ))
  have hγ1_0 : ∀ θ ∈ D, γ₁ 0 θ = ft2RayPoint i z (u 0 θ) := fun θ hθ => hX0 i z hz_chi (u 0 θ) hθ.1
  have hγ2_0 : ∀ θ ∈ D, γ₂ 0 θ = ft2RayPoint j (k5Transition i j z) (s 0 θ) := fun θ hθ => by
    dsimp only [γ₂]; rw [hw0_eq]; exact hX0 j _ hw0_chj (s 0 θ) hθ.2
  have hγ0_eq : ∀ θ ∈ D, γ₁ 0 θ = γ₂ 0 θ := by
    intro θ hθ
    rw [hγ1_0 θ hθ, hγ2_0 θ hθ]
    have hland_ij0 : ft2RayPoint i z (ft2HitTime i j z) = ft2RayPoint j (k5Transition i j z) 0 := by
      funext idx
      have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hij).2.2.2.2.1 idx
      simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at hL
      have hr := congrArg (residue (N + 1)) hL
      rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue,
          hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hij, hres_pt.2 i j z hij] at hr
      rw [← (hJC.2.2.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan hz_chi
            (mem_ball_zero_iff.2 (hfit.2.2 i j z hij))).1,
          ← (hJC.2.2.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan hw0_chj
            (mem_ball_self hρ₀)).1]
      exact hr
    have hmul := hJC.2.2.2.2.2.1 i j z (hres_pt.1 i j z hij)
    dsimp only [u, s]; rw [hτij0, hc0, hτjl0]
    calc ft2RayPoint i z (ft2HitTime i j z + k5Multiplier i j z * (θ * ft2HitTime j l (k5Transition i j z)))
        = ft2RayPoint i z (ft2HitTime i j z) +
            (θ * ft2HitTime j l (k5Transition i j z)) • (k5Multiplier i j z • ft2RayDir i z) := by
          simp only [ft2RayPoint, add_smul, smul_smul, add_assoc, mul_comm]
      _ = ft2RayPoint j (k5Transition i j z) 0 +
            (θ * ft2HitTime j l (k5Transition i j z)) • ft2RayDir j (k5Transition i j z) := by
          rw [hland_ij0, ← hmul]
      _ = ft2RayPoint j (k5Transition i j z) (θ * ft2HitTime j l (k5Transition i j z)) := by
          simp [ft2RayPoint]
  have hStepA : ∀ k : ℕ, k ≤ N + 1 → ∀ θ ∈ D, ∀ m : Index,
      jetTrunc k (fun ε => γ₁ ε θ m) = jetTrunc k (fun ε => γ₂ ε θ m) := by
    intro k
    induction k with
    | zero =>
      intro _ θ hθ m
      rw [hJC.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      intro j' hj'
      have hj0 : j' = 0 := Nat.eq_zero_of_le_zero hj'
      subst hj0
      simp only [ampTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        iteratedDeriv_zero]
      exact congrFun (hγ0_eq θ hθ) m
    | succ k' ih =>
      intro hk'
      have ih_pos : ∀ θ ∈ D, ∀ a' : Index, jetTrunc k' (fun ε => γ₁ ε θ a') = jetTrunc k' (fun ε => γ₂ ε θ a') :=
        fun θ hθ a' => ih (by omega) θ hθ a'
      have ih_vel : ∀ θ ∈ D, ∀ a' : Index,
          jetTrunc k' (fun ε => deriv (fun θ' => γ₁ ε θ' a') θ) =
            jetTrunc k' (fun ε => deriv (fun θ' => γ₂ ε θ' a') θ) := fun θ hθ a' =>
        hJC.2.1.2.2.2.1 k' (F := fun p => γ₁ p.1 p.2 a') (G := fun p => γ₂ p.1 p.2 a')
          (hγ1A θ hθ a') (hγ2A θ hθ a')
          (Filter.eventually_of_mem (hD_open.mem_nhds hθ) fun θ' hθ' => ih_pos θ' hθ' a')
      have hd2_diff : ∀ θ ∈ D, ∀ m : Index,
          jetTrunc (k' + 1) (fun ε =>
            deriv (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m - γ₂ ε θ'' m) θ') θ) = 0 := by
        intro θ hθ m
        let Y₁ : ℂ → Bool × Index → ℂ := fun ε bi =>
          if bi.1 then deriv (fun θ' => γ₁ ε θ' bi.2) θ else γ₁ ε θ bi.2
        let Y₂ : ℂ → Bool × Index → ℂ := fun ε bi =>
          if bi.1 then deriv (fun θ' => γ₂ ε θ' bi.2) θ else γ₂ ε θ bi.2
        have hY1A : ∀ bi : Bool × Index, AnalyticAt ℂ (fun ε => Y₁ ε bi) 0 := fun bi => by
          rcases bi with ⟨b', a'⟩
          cases b' with
          | false =>
            exact rtbc2_slice_eps (hγ1A θ hθ a')
          | true =>
            exact rtbc2_slice_eps (hJC.2.1.2.1 (hγ1A θ hθ a'))
        have hY2A : ∀ bi : Bool × Index, AnalyticAt ℂ (fun ε => Y₂ ε bi) 0 := fun bi => by
          rcases bi with ⟨b', a'⟩
          cases b' with
          | false =>
            exact rtbc2_slice_eps (hγ2A θ hθ a')
          | true =>
            exact rtbc2_slice_eps (hJC.2.1.2.1 (hγ2A θ hθ a'))
        have hjet_Y : jetTruncVec k' Y₁ = jetTruncVec k' Y₂ := funext fun bi => by
          rcases bi with ⟨b', a'⟩
          cases b' with
          | false =>
            exact ih_pos θ hθ a'
          | true =>
            exact ih_vel θ hθ a'
        have hy0_in : γ₁ 0 θ ∈ ball (0 : MPt) r_pt := by
          rw [hγ1_0 θ hθ]; exact hJC.2.2.2.2.2.2.2.1 hfit hz_chi hθ.1
        let Hchr : ℂ × (Bool × Index → ℂ) → ℂ := fun q =>
          christoffelAction (R.lift.auxMetric q.1) (fun a' => q.2 (false, a'))
            (fun a' => q.2 (true, a')) (fun a' => q.2 (true, a')) m
        have hHchrA : AnalyticAt ℂ Hchr (0, Y₁ 0) := by
          have hAA := hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ (by rw [hCan.1]; exact hy0_in)
          have hAdet := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hy0_in)).1
          have hF0 := rtbc_christoffelAction_joint_analyticAt R.lift.auxMetric hAA hAdet m
            (v₀ := fun a' => Y₁ 0 (true, a'))
          exact AnalyticAt.comp
            (g := fun p : ℂ × (MPt × MPt) => christoffelAction (R.lift.auxMetric p.1) p.2.1 p.2.2 p.2.2 m)
            (f := fun q : ℂ × (Bool × Index → ℂ) => (q.1, (fun a' => q.2 (false, a'), fun a' => q.2 (true, a'))))
            hF0 (analyticAt_fst.prod
              ((AnalyticAt.pi fun a' => AnalyticAt.comp (g := fun v : Bool × Index → ℂ => v (false, a'))
                (f := Prod.snd) ((ContinuousLinearMap.proj (false, a') : (Bool × Index → ℂ) →L[ℂ] ℂ).analyticAt _)
                analyticAt_snd).prod
               (AnalyticAt.pi fun a' => AnalyticAt.comp (g := fun v : Bool × Index → ℂ => v (true, a'))
                (f := Prod.snd) ((ContinuousLinearMap.proj (true, a') : (Bool × Index → ℂ) →L[ℂ] ℂ).analyticAt _)
                analyticAt_snd)))
        have hHchr_const : ∀ᶠ y : Bool × Index → ℂ in 𝓝 (Y₁ 0), Hchr (0, y) = Hchr (0, Y₁ 0) := by
          have hev_b : ∀ᶠ y : Bool × Index → ℂ in 𝓝 (Y₁ 0), (fun a' => y (false, a')) ∈ ball (0 : MPt) r_pt :=
            (continuous_pi fun a' : Index => continuous_apply (false, a')).continuousAt.eventually
              (isOpen_ball.mem_nhds hy0_in)
          refine hev_b.mono fun y hy => ?_
          have h0_y : ∀ᶠ u' in 𝓝 (fun a' => y (false, a')), R.lift.auxMetric 0 u' = FixedTangent.metric :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun u' hu' =>
              hJC.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan hu'
          have h0_0 : ∀ᶠ u' in 𝓝 (fun a' => Y₁ 0 (false, a')), R.lift.auxMetric 0 u' = FixedTangent.metric :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hy0_in) fun u' hu' =>
              hJC.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan hu'
          dsimp only [Hchr]
          rw [rtbc_christoffelAction_eq_zero_of_const h0_y, rtbc_christoffelAction_eq_zero_of_const h0_0]
        have hchr_eq := hJC.2.1.2.2.2.2.2.2.2.2.2.1 k' Hchr Y₁ Y₂ hHchrA hY1A hY2A hHchr_const hjet_Y
        have hg1 := rtbc_jetTrunc_zero_le hk' (hγ1_geod θ hθ m)
        have hg2 := rtbc_jetTrunc_zero_le hk' (hγ2_geod θ hθ m)
        have hY0 : Y₁ 0 = Y₂ 0 := funext fun bi => by
          have hr := congrArg (residue k') (congrFun hjet_Y bi)
          change residue k' (jetTrunc k' (fun ε => Y₁ ε bi)) = residue k' (jetTrunc k' (fun ε => Y₂ ε bi)) at hr
          rwa [C_6_jet_trunc_residue, C_6_jet_trunc_residue] at hr
        have hchr1_A : AnalyticAt ℂ (fun ε => Hchr (ε, Y₁ ε)) 0 :=
          AnalyticAt.comp (g := Hchr) (f := fun ε => (ε, Y₁ ε)) hHchrA (analyticAt_id.prod (AnalyticAt.pi hY1A))
        have hchr2_A : AnalyticAt ℂ (fun ε => Hchr (ε, Y₂ ε)) 0 :=
          AnalyticAt.comp (g := Hchr) (f := fun ε => (ε, Y₂ ε)) (hY0 ▸ hHchrA) (analyticAt_id.prod (AnalyticAt.pi hY2A))
        have hd2_1A : AnalyticAt ℂ (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m) θ') θ) 0 :=
          rtbc2_slice_eps (hJC.2.1.2.1 (hJC.2.1.2.1 (hγ1A θ hθ m)))
        have hd2_2A : AnalyticAt ℂ (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₂ ε θ'' m) θ') θ) 0 :=
          rtbc2_slice_eps (hJC.2.1.2.1 (hJC.2.1.2.1 (hγ2A θ hθ m)))
        change jetTrunc (k' + 1) (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m) θ') θ + Hchr (ε, Y₁ ε)) = 0 at hg1
        change jetTrunc (k' + 1) (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₂ ε θ'' m) θ') θ + Hchr (ε, Y₂ ε)) = 0 at hg2
        rw [rtbc2_jetTrunc_add (k' + 1) hd2_1A hchr1_A] at hg1
        rw [rtbc2_jetTrunc_add (k' + 1) hd2_2A hchr2_A] at hg2
        have hd2_eq : jetTrunc (k' + 1) (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m) θ') θ) =
            jetTrunc (k' + 1) (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₂ ε θ'' m) θ') θ) := by
          rw [eq_neg_of_add_eq_zero_left hg1, eq_neg_of_add_eq_zero_left hg2, hchr_eq]
        have hev_lin : (fun ε => deriv (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m - γ₂ ε θ'' m) θ') θ) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => deriv (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m) θ') θ -
              deriv (fun θ' => deriv (fun θ'' => γ₂ ε θ'' m) θ') θ := by
          obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
            ((hγ1A θ hθ m).eventually_analyticAt.and (hγ2A θ hθ m).eventually_analyticAt)
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hδ) fun ε hε => ?_
          have hfeq : (fun θ' => deriv (fun θ'' => γ₁ ε θ'' m - γ₂ ε θ'' m) θ') =ᶠ[𝓝 θ]
              fun θ' => deriv (fun θ'' => γ₁ ε θ'' m) θ' - deriv (fun θ'' => γ₂ ε θ'' m) θ' :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds θ hδ) fun θ' hθ' => by
              have hmem : (ε, θ') ∈ ball ((0 : ℂ), θ) δ := by rw [← ball_prod_same]; exact ⟨hε, hθ'⟩
              exact ((rtbc2_slice_snd (hball hmem).1).differentiableAt.hasDerivAt.fun_sub
                (rtbc2_slice_snd (hball hmem).2).differentiableAt.hasDerivAt).deriv
          have hmem0 : (ε, θ) ∈ ball ((0 : ℂ), θ) δ := by rw [← ball_prod_same]; exact ⟨hε, mem_ball_self hδ⟩
          dsimp only
          rw [hfeq.deriv_eq]
          exact ((rtbc2_slice_snd (hball hmem0).1).deriv.differentiableAt.hasDerivAt.fun_sub
            (rtbc2_slice_snd (hball hmem0).2).deriv.differentiableAt.hasDerivAt).deriv
        rw [rtbc2_jetTrunc_congr (k' + 1) hev_lin, rtbc2_jetTrunc_sub (k' + 1) hd2_1A hd2_2A, hd2_eq, sub_self]
      intro θ hθ m
      have hd1_zero : ∀ θ' ∈ D, jetTrunc (k' + 1) (fun ε => deriv (fun θ'' => γ₁ ε θ'' m - γ₂ ε θ'' m) θ') = 0 := by
        refine rtbc_jetTrunc_const_on_open_preconnected (k' + 1) hD_open hD_conv.isPreconnected h0D
          (F := fun p => deriv (fun θ'' => γ₁ p.1 θ'' m - γ₂ p.1 θ'' m) p.2)
          (fun θ' hθ' => hJC.2.1.2.1 ((hγ1A θ' hθ' m).fun_sub (hγ2A θ' hθ' m))) ?_
          (fun θ' hθ' => hd2_diff θ' hθ' m)
        have hev : (fun ε => deriv (fun θ'' => γ₁ ε θ'' m - γ₂ ε θ'' m) 0) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => deriv (fun θ'' => γ₁ ε θ'' m) 0 - deriv (fun θ'' => γ₂ ε θ'' m) 0 := by
          have h1 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
            ((hγ1A 0 h0D m).eventually_analyticAt.and (hγ2A 0 h0D m).eventually_analyticAt)
          exact h1.mono fun ε ⟨h1ε, h2ε⟩ =>
            ((rtbc2_slice_snd h1ε).differentiableAt.hasDerivAt.fun_sub
              (rtbc2_slice_snd h2ε).differentiableAt.hasDerivAt).deriv
        rw [rtbc2_jetTrunc_congr (k' + 1) hev,
          rtbc2_jetTrunc_sub (k' + 1) (rtbc2_slice_eps (hJC.2.1.2.1 (hγ1A 0 h0D m)))
            (rtbc2_slice_eps (hJC.2.1.2.1 (hγ2A 0 h0D m))),
          rtbc_jetTrunc_le hk' (hγ_init_vel m), sub_self]
      have hpos_zero := rtbc_jetTrunc_const_on_open_preconnected (k' + 1) hD_open hD_conv.isPreconnected h0D
        (F := fun p => γ₁ p.1 p.2 m - γ₂ p.1 p.2 m)
        (fun θ' hθ' => (hγ1A θ' hθ' m).fun_sub (hγ2A θ' hθ' m))
        (by
          rw [rtbc2_jetTrunc_sub (k' + 1) (rtbc2_slice_eps (hγ1A 0 h0D m)) (rtbc2_slice_eps (hγ2A 0 h0D m)),
            rtbc_jetTrunc_le hk' (hγ_init_pos m), sub_self])
        hd1_zero θ hθ
      rw [rtbc2_jetTrunc_sub (k' + 1) (rtbc2_slice_eps (hγ1A θ hθ m)) (rtbc2_slice_eps (hγ2A θ hθ m))] at hpos_zero
      exact sub_eq_zero.1 hpos_zero
  have hStepA_vel : ∀ θ ∈ D, ∀ m : Index,
      jetTrunc (N + 1) (fun ε => deriv (fun θ' => γ₁ ε θ' m) θ) =
        jetTrunc (N + 1) (fun ε => deriv (fun θ' => γ₂ ε θ' m) θ) := fun θ hθ m =>
    hJC.2.1.2.2.2.1 (N + 1) (F := fun p => γ₁ p.1 p.2 m) (G := fun p => γ₂ p.1 p.2 m)
      (hγ1A θ hθ m) (hγ2A θ hθ m)
      (Filter.eventually_of_mem (hD_open.mem_nhds hθ) fun θ' hθ' => hStepA (N + 1) le_rfl θ' hθ' m)
  exact ⟨hD_open, hD_conv, h0D, h1D, hStepA (N + 1) le_rfl, hStepA_vel⟩

/-! ### Step 2d: Hit-time cocycle `u ε 1 ≡ τ_il ε` -/

private theorem rtbc_triple_hit_cocycle [BundleCocHyp T_5_4_strict_ray_tractor_transport_v1] [BundleCocHyp T_5_7_strict_contact_multiplier_v1] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_moser_local_moving_contact_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] [BundleCocHyp T_6_jet_multivariate_comp_inner] [BundleCocHyp T_6_jet_trunc_residue] [BundleCocHyp T_5_flat_charts_cocycle] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCG : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i))
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d ft14LightConstBundle R)
    {i j l : K5Chart} {z : P9Pt}
    (hij : z ∈ C.overlap i j) (hil : z ∈ C.overlap i l)
    (hjl : k5Transition i j z ∈ C.overlap j l) :
    let w : ℂ → P9Pt := fun ε => ft4PolyTransition C.point ε i j z
    let c : ℂ → ℂ := fun ε => strictContactMultiplier C ε i j z
    let τ_ij : ℂ → ℂ := fun ε => rtbcTauPoly N R i j ε z
    let τ_il : ℂ → ℂ := fun ε => rtbcTauPoly N R i l ε z
    let τ_jl : ℂ → ℂ := fun ε => rtbcTauPoly N R j l ε (w ε)
    let u : ℂ → ℂ → ℂ := fun ε θ => τ_ij ε + c ε * (θ * τ_jl ε)
    jetTrunc (N + 1) (fun ε => u ε 1) = jetTrunc (N + 1) τ_il := by
  intro w c τ_ij τ_il τ_jl u
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hchart_open : ∀ k : K5Chart, IsOpen (C.chart k) := fun k => by
    rw [← (hGraph.1.2.2.1 k).1]; exact (hGraph.1.2.1 k k).1
  have hres_pt := hJC.2.2.2.1 C hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  obtain ⟨_, hτ0, hXA, _, _, hτA⟩ := rtbc_xpoly_props C d ft14LightConstBundle R hP hGraph hCan
  obtain ⟨_, _, _, h1D, hStepA, _⟩ := rtbc_triple_match_on_D C d R hP hGraph hCG hCan hij hil hjl
  let s : ℂ → ℂ → ℂ := fun ε θ => θ * τ_jl ε
  let γ₁ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R i ε z (u ε θ)
  let γ₂ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R j ε (w ε) (s ε θ)
  let φ := ft4PolyTransition C.point
  let b0 : Index := (p1Other i.2, p1Other i.1)
  have hz_chi : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hij
  have hw0_eq : w 0 = k5Transition i j z := hres_pt.2 i j z hij
  have hw0_chj : k5Transition i j z ∈ C.chart j := (hGraph.1.2.1 j l).2 hjl
  have hφ_ij_A : AnalyticAt ℂ w 0 := AnalyticAt.pi fun q => by
    have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hij q
    rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact rtbc2_slice_eps hpt.1
  have hφ_il_A : AnalyticAt ℂ (fun ε => φ ε i l z) 0 := AnalyticAt.pi fun q => by
    have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i l z hil q
    rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact rtbc2_slice_eps hpt.1
  have hφ_jl_A : AnalyticAt ℂ (fun p : ℂ × P9Pt => φ p.1 j l p.2) (0, k5Transition i j z) :=
    AnalyticAt.pi fun q => by
      have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 j l _ hjl q
      rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact hpt.1
  have hcA : AnalyticAt ℂ c 0 := rtbc2_slice_eps (C_5_7_strict_contact_multiplier_v1.1 C hGraph.1 i j hij)
  have hc0 : c 0 = k5Multiplier i j z :=
    C_5_7_strict_contact_multiplier_v1.2.1 C hGraph.1 i j hij (hres_pt.1 i j z hij) (hres_pt.2 i j)
  have hτijA : AnalyticAt ℂ τ_ij 0 := rtbc2_slice_eps (hτA i j 0 z hij)
  have hτjlA : AnalyticAt ℂ τ_jl 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => rtbcTauPoly N R j l p.1 p.2) (f := fun ε => (ε, w ε))
      (hw0_eq.symm ▸ hτA j l 0 _ hjl) (analyticAt_id.prod hφ_ij_A)
  have hτij0 : τ_ij 0 = ft2HitTime i j z := hτ0 i j z hij
  have hτjl0 : τ_jl 0 = ft2HitTime j l (k5Transition i j z) := by
    dsimp only [τ_jl]; rw [hw0_eq]; exact hτ0 j l _ hjl
  have hu1_A : AnalyticAt ℂ (fun ε => u ε 1) 0 :=
    hτijA.fun_add (hcA.fun_mul (analyticAt_const.fun_mul hτjlA))
  have hτil_rayA : AnalyticAt ℂ (fun ε => R.lift.hitTime ε i l z) 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i l z hil).1
  have hu1_0 : u 0 1 = R.lift.hitTime 0 i l z := by
    rw [hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i l z hil]
    simp only [u, one_mul, hτij0, hc0, hτjl0]
    exact (rtbc_flat_hitTime_cocycle C d ft14LightConstBundle R hP hGraph hCan hij hil hjl).symm
  have hland_1 : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (u ε 1) b0) =
      jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i l z) b0) := by
    have h1 : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (u ε 1) b0) =
        jetTrunc (N + 1) (fun ε => γ₁ ε 1 b0) := by
      have hXi2 : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => rtbcXpoly N R i p.1 z p.2 b0) (0, t) :=
        fun t ht => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 b0)
          (f := fun p : ℂ × ℂ => ((p.1, z), p.2)) (hXA i 0 z hz_chi t ht b0)
          ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
      have hRi2 : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 i z p.2 b0) (0, t) :=
        fun t ht => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_chi) t (by rw [hCan.2.2.1]; exact ht)).1 b0
      exact rtbc2_jetTrunc_eq_of_comp_eq (N + 1)
        (F₁ := fun p => R.lift.rayPoint p.1 i z p.2 b0) (F₂ := fun p => rtbcXpoly N R i p.1 z p.2 b0)
        (hRi2 _ h1D.1) (hXi2 _ h1D.1) hu1_A
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds h1D.1) fun t _ => (rtbc2_jetTrunc_xpoly N R i z t b0).symm)
    have h2 : jetTrunc (N + 1) (fun ε => γ₁ ε 1 b0) = jetTrunc (N + 1) (fun ε => γ₂ ε 1 b0) :=
      hStepA 1 h1D b0
    have hw_comp0 : φ 0 j l (w 0) = k5Transition i l z := by
      dsimp only [φ]; rw [hw0_eq, hres_pt.2 j l _ hjl]
      exact (C_5_flat_charts_cocycle.2.2.1 i j l z (hres_pt.1 i j z hij) (hres_pt.1 j l _ hjl)).2.1
    have hwl_ch : k5Transition i l z ∈ C.chart l := by
      have hres_w : (fun m => residue (N + 1) (C.point i l z m)) = k5Transition i l z := by
        rw [← hres_pt.2 i l z hil]; funext m; exact (hJC.1.1 (N + 1) _).symm
      exact (hGraph.1.2.1 l i).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 i l z hil).1)
    have h3 : jetTrunc (N + 1) (fun ε => γ₂ ε 1 b0) =
        jetTrunc (N + 1) (fun ε => rtbcXpoly N R l ε (φ ε j l (w ε)) 0 b0) := by
      have hs1 : ∀ ε, s ε 1 = rtbcTauPoly N R j l ε (w ε) := fun ε => by simp [s, τ_jl]
      have hL_A : AnalyticAt ℂ (fun p : ℂ × P9Pt => rtbcXpoly N R j p.1 p.2 (rtbcTauPoly N R j l p.1 p.2) b0) (0, w 0) :=
        AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R j p.1.1 p.1.2 p.2 b0)
          (f := fun p : ℂ × P9Pt => (p, rtbcTauPoly N R j l p.1 p.2))
          (by dsimp only; rw [hw0_eq, hτ0 j l _ hjl]; exact hXA j 0 _ hw0_chj _ (mem_ball_zero_iff.2 (hfit.2.2 j l _ hjl)) b0)
          (analyticAt_id.prod (hw0_eq.symm ▸ hτA j l 0 _ hjl))
      have hR_A : AnalyticAt ℂ (fun p : ℂ × P9Pt => rtbcXpoly N R l p.1 (φ p.1 j l p.2) 0 b0) (0, w 0) :=
        AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R l p.1.1 p.1.2 p.2 b0)
          (f := fun p : ℂ × P9Pt => ((p.1, φ p.1 j l p.2), (0 : ℂ)))
          (by dsimp only; rw [hw_comp0]; exact hXA l 0 _ hwl_ch 0 (mem_ball_self hρ₀) b0)
          ((analyticAt_fst.prod (hw0_eq.symm ▸ hφ_jl_A)).prod analyticAt_const)
      have hnhds : ∀ᶠ v in 𝓝 (w 0),
          jetTrunc (N + 1) (fun ε => rtbcXpoly N R j ε v (rtbcTauPoly N R j l ε v) b0) =
            jetTrunc (N + 1) (fun ε => rtbcXpoly N R l ε (φ ε j l v) 0 b0) := by
        filter_upwards [(hGraph.1.2.1 j l).1.mem_nhds (hw0_eq.symm ▸ hjl)] with v hv_ov
        have hv_chj : v ∈ C.chart j := (hGraph.1.2.1 j l).2 hv_ov
        have hτvA : AnalyticAt ℂ (fun ε => R.lift.hitTime ε j l v) 0 :=
          (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 j l v hv_ov).1
        have hτv0 : R.lift.hitTime 0 j l v = ft2HitTime j l v := hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j l v hv_ov
        have hτv0_in : ft2HitTime j l v ∈ ball (0 : ℂ) ρ₀ := mem_ball_zero_iff.2 (hfit.2.2 j l v hv_ov)
        have hτpvA : AnalyticAt ℂ (fun ε => rtbcTauPoly N R j l ε v) 0 := rtbc2_slice_eps (hτA j l 0 v hv_ov)
        have hXj2 : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => rtbcXpoly N R j p.1 v p.2 b0) (0, t) :=
          fun t ht => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R j p.1.1 p.1.2 p.2 b0)
            (f := fun p : ℂ × ℂ => ((p.1, v), p.2)) (hXA j 0 v hv_chj t ht b0)
            ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
        have hRj2 : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 j v p.2 b0) (0, t) :=
          fun t ht => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 j v (Or.inl hv_chj) t (by rw [hCan.2.2.1]; exact ht)).1 b0
        have ha1 : jetTrunc (N + 1) (fun ε => rtbcXpoly N R j ε v (rtbcTauPoly N R j l ε v) b0) =
            jetTrunc (N + 1) (fun ε => rtbcXpoly N R j ε v (R.lift.hitTime ε j l v) b0) :=
          C_6_jet_multivariate_comp_inner (Fin 1) (N + 1)
            (fun q : ℂ × (Fin 1 → ℂ) => rtbcXpoly N R j q.1 v (q.2 0) b0)
            (fun ε _ => rtbcTauPoly N R j l ε v) (fun ε _ => R.lift.hitTime ε j l v)
            (AnalyticAt.pi fun _ => hτpvA) (AnalyticAt.pi fun _ => hτvA)
            (AnalyticAt.comp (g := fun p : ℂ × ℂ => rtbcXpoly N R j p.1 v p.2 b0)
              (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0))
              (by dsimp only; rw [hτ0 j l v hv_ov]; exact hXj2 _ hτv0_in)
              (analyticAt_fst.prod (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
                ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _) analyticAt_snd)))
            (funext fun _ => rtbc2_jetTrunc_taupoly N R j l v)
        have ha2 : jetTrunc (N + 1) (fun ε => rtbcXpoly N R j ε v (R.lift.hitTime ε j l v) b0) =
            jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε j v (R.lift.hitTime ε j l v) b0) :=
          rtbc2_jetTrunc_eq_of_comp_eq (N + 1)
            (F₁ := fun p => rtbcXpoly N R j p.1 v p.2 b0) (F₂ := fun p => R.lift.rayPoint p.1 j v p.2 b0)
            (by show AnalyticAt ℂ (fun p : ℂ × ℂ => rtbcXpoly N R j p.1 v p.2 b0) (0, R.lift.hitTime 0 j l v)
                rw [hτv0]; exact hXj2 _ hτv0_in)
            (by show AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rayPoint p.1 j v p.2 b0) (0, R.lift.hitTime 0 j l v)
                rw [hτv0]; exact hRj2 _ hτv0_in)
            hτvA
            (Filter.eventually_of_mem
              (isOpen_ball.mem_nhds (by show R.lift.hitTime 0 j l v ∈ ball (0 : ℂ) ρ₀; rw [hτv0]; exact hτv0_in))
              fun t _ => rtbc2_jetTrunc_xpoly N R j v t b0)
        have ha3 : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε j v (R.lift.hitTime ε j l v) b0) =
            jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε l (φ ε j l v) 0 b0) := by
          have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 j l v hv_ov).2.2.2.2.1 b0
          simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at hL; exact hL
        have ha4 : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε l (φ ε j l v) 0 b0) =
            jetTrunc (N + 1) (fun ε => rtbcXpoly N R l ε (φ ε j l v) 0 b0) := by
          have hφv0 : φ 0 j l v = k5Transition j l v := hres_pt.2 j l v hv_ov
          have hφv_ch : φ 0 j l v ∈ C.chart l := by
            have hres_w : (fun m => residue (N + 1) (C.point j l v m)) = k5Transition j l v := by
              rw [← hφv0]; funext m; exact (hJC.1.1 (N + 1) _).symm
            rw [hφv0]; exact (hGraph.1.2.1 l j).2 (hres_w ▸ (hGraph.1.2.2.2.2.2.1 j l v hv_ov).1)
          have hφv_base : φ 0 j l v ∈ readoutRayBase C R l := by
            right; rw [Set.mem_iUnion]; refine ⟨j, v, hv_ov, ?_⟩
            simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl
          have hRl0A : AnalyticAt ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 l p.2 0 b0) (0, φ 0 j l v) :=
            AnalyticAt.comp (g := fun q : ℂ × P9Pt × ℂ => R.lift.rayPoint q.1 l q.2.1 q.2.2 b0)
              (f := fun p : ℂ × P9Pt => (p.1, p.2, (0 : ℂ)))
              ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 l _ hφv_base).1 b0)
              (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
          have hXl0A : AnalyticAt ℂ (fun p : ℂ × P9Pt => rtbcXpoly N R l p.1 p.2 0 b0) (0, φ 0 j l v) :=
            AnalyticAt.comp (g := fun q : (ℂ × P9Pt) × ℂ => rtbcXpoly N R l q.1.1 q.1.2 q.2 b0)
              (f := fun p : ℂ × P9Pt => (p, (0 : ℂ))) (hXA l 0 _ hφv_ch 0 (mem_ball_self hρ₀) b0)
              (analyticAt_id.prod analyticAt_const)
          have hφvA : AnalyticAt ℂ (fun ε => φ ε j l v) 0 := AnalyticAt.pi fun q => by
            have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 j l v hv_ov q
            rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact rtbc2_slice_eps hpt.1
          exact rtbc2_jetTrunc_eq_of_comp_pi_eq (N + 1)
            (F₁ := fun p : ℂ × P9Pt => R.lift.rayPoint p.1 l p.2 0 b0)
            (F₂ := fun p : ℂ × P9Pt => rtbcXpoly N R l p.1 p.2 0 b0)
            hRl0A hXl0A
            (fun r => AnalyticAt.comp (g := fun u' : P9Pt => u' r) (f := fun ε => φ ε j l v)
              ((ContinuousLinearMap.proj r : P9Pt →L[ℂ] ℂ).analyticAt _) hφvA)
            (Filter.eventually_of_mem ((hchart_open l).mem_nhds hφv_ch) fun u' _ =>
              (rtbc2_jetTrunc_xpoly N R l u' 0 b0).symm)
        exact ha1.trans (ha2.trans (ha3.trans ha4))
      have h0 := rtbc2_jetTrunc_eq_of_comp_pi_eq (N + 1)
        (F₁ := fun p : ℂ × P9Pt => rtbcXpoly N R j p.1 p.2 (rtbcTauPoly N R j l p.1 p.2) b0)
        (F₂ := fun p : ℂ × P9Pt => rtbcXpoly N R l p.1 (φ p.1 j l p.2) 0 b0)
        hL_A hR_A
        (fun r => AnalyticAt.comp (g := fun u' : P9Pt => u' r) (f := w)
          ((ContinuousLinearMap.proj r : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_ij_A) hnhds
      change jetTrunc (N + 1) (fun ε => rtbcXpoly N R j ε (w ε) (s ε 1) b0) = _
      simp_rw [hs1]; exact h0
    have h4 : jetTrunc (N + 1) (fun ε => rtbcXpoly N R l ε (φ ε j l (w ε)) 0 b0) =
        jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i l z) b0) := by
      have hφ_coc : jetTruncVec (N + 1) (fun ε => φ ε j l (w ε)) = jetTruncVec (N + 1) (fun ε => φ ε i l z) :=
        ((C_5_moser_local_moving_contact_v1.1 C hGraph.1).2.2 i j l z hij
          (by show ft4PolyTransition C.point 0 i j z ∈ C.overlap j l; rw [hres_pt.2 i j z hij]; exact hjl)).2
      have hcomp_l : jetTrunc (N + 1) (fun ε => rtbcXpoly N R l ε (φ ε j l (w ε)) 0 b0) =
          jetTrunc (N + 1) (fun ε => rtbcXpoly N R l ε (φ ε i l z) 0 b0) :=
        C_6_jet_multivariate_comp_inner (Fin 5) (N + 1)
          (fun p : ℂ × P9Pt => rtbcXpoly N R l p.1 p.2 0 b0)
          (fun ε => φ ε j l (w ε)) (fun ε => φ ε i l z)
          (AnalyticAt.comp (g := fun p : ℂ × P9Pt => φ p.1 j l p.2) (f := fun ε => (ε, w ε))
            (hw0_eq.symm ▸ hφ_jl_A) (analyticAt_id.prod hφ_ij_A))
          hφ_il_A
          (AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R l p.1.1 p.1.2 p.2 b0)
            (f := fun p : ℂ × P9Pt => (p, (0 : ℂ)))
            (by rw [hw_comp0]; exact hXA l 0 _ hwl_ch 0 (mem_ball_self hρ₀) b0)
            (analyticAt_id.prod analyticAt_const))
          hφ_coc
      have hφil0 : φ 0 i l z = k5Transition i l z := hres_pt.2 i l z hil
      have hφil_base : φ 0 i l z ∈ readoutRayBase C R l := by
        right; rw [Set.mem_iUnion]; refine ⟨i, z, hil, ?_⟩
        simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]; rfl
      have hXl0A : AnalyticAt ℂ (fun p : ℂ × P9Pt => rtbcXpoly N R l p.1 p.2 0 b0) (0, φ 0 i l z) :=
        AnalyticAt.comp (g := fun q : (ℂ × P9Pt) × ℂ => rtbcXpoly N R l q.1.1 q.1.2 q.2 b0)
          (f := fun p : ℂ × P9Pt => (p, (0 : ℂ)))
          (hφil0.symm ▸ hXA l 0 _ hwl_ch 0 (mem_ball_self hρ₀) b0) (analyticAt_id.prod analyticAt_const)
      have hRl0A : AnalyticAt ℂ (fun p : ℂ × P9Pt => R.lift.rayPoint p.1 l p.2 0 b0) (0, φ 0 i l z) :=
        AnalyticAt.comp (g := fun q : ℂ × P9Pt × ℂ => R.lift.rayPoint q.1 l q.2.1 q.2.2 b0)
          (f := fun p : ℂ × P9Pt => (p.1, p.2, (0 : ℂ)))
          ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 l _ hφil_base).1 b0)
          (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
      have hXl_eq_Rl : jetTrunc (N + 1) (fun ε => rtbcXpoly N R l ε (φ ε i l z) 0 b0) =
          jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε l (φ ε i l z) 0 b0) :=
        rtbc2_jetTrunc_eq_of_comp_pi_eq (N + 1)
          (F₁ := fun p : ℂ × P9Pt => rtbcXpoly N R l p.1 p.2 0 b0)
          (F₂ := fun p : ℂ × P9Pt => R.lift.rayPoint p.1 l p.2 0 b0)
          hXl0A hRl0A
          (fun r => AnalyticAt.comp (g := fun u' : P9Pt => u' r) (f := fun ε => φ ε i l z)
            ((ContinuousLinearMap.proj r : P9Pt →L[ℂ] ℂ).analyticAt _) hφ_il_A)
          (Filter.eventually_of_mem
            ((hchart_open l).mem_nhds (by show φ 0 i l z ∈ C.chart l; rw [hφil0]; exact hwl_ch))
            fun u' _ => rtbc2_jetTrunc_xpoly N R l u' 0 b0)
      have hland_il : jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε i z (R.lift.hitTime ε i l z) b0) =
          jetTrunc (N + 1) (fun ε => R.lift.rayPoint ε l (φ ε i l z) 0 b0) := by
        have hL := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i l z hil).2.2.2.2.1 b0
        simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw] at hL; exact hL
      exact hcomp_l.trans (hXl_eq_Rl.trans hland_il.symm)
    exact h1.trans (h2.trans (h3.trans h4))
  have hu_eq_hit := rtbc_ray_time_inj C d ft14LightConstBundle R hGraph hCan hz_chi
    hu1_A hτil_rayA hu1_0 h1D.1 hland_1
  exact hu_eq_hit.trans (rtbc2_jetTrunc_taupoly N R i l z).symm

/-! ### Step 3: Triple-overlap parallel transport cocycle -/

private theorem rtbc_triple_transport_cocycle [BundleCocHyp T_5_4_strict_ray_tractor_transport_v1] [BundleCocHyp T_5_7_strict_contact_multiplier_v1] [BundleCocHyp T_4_2_tractor_linear] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_moser_local_moving_contact_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] [BundleCocHyp T_6_jet_multivariate_comp_inner] [BundleCocHyp T_6_jet_trunc_residue] [BundleCocHyp T_5_flat_charts_cocycle] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCG : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i))
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d ft14LightConstBundle R)
    (U_poly : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hΩ_open : ∀ k : K5Chart, IsOpen (rtbcOmega N Λ R ρ₀ k))
    (hΩ_zero : ∀ k : K5Chart, ∀ z ∈ C.chart k, ∀ t ∈ ball (0 : ℂ) ρ₀, ((0, z), t) ∈ rtbcOmega N Λ R ρ₀ k)
    (hApolyA : ∀ k : K5Chart, ∀ z ∈ C.chart k, ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ l' k' : Fin 6,
      AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => rtbcApoly N Λ R k p l' k') ((0, z), t))
    (hU_ana : ∀ k : K5Chart, ∀ l' k' : Fin 6, AnalyticOnNhd ℂ (fun p => U_poly k p l' k') (rtbcOmega N Λ R ρ₀ k))
    (hU_init : ∀ k : K5Chart, ∀ p ∈ rtbcOmega N Λ R ρ₀ k, U_poly k (p.1, 0) = 1)
    (hU_ode : ∀ k : K5Chart, ∀ p ∈ rtbcOmega N Λ R ρ₀ k, ∀ u : Fin 6 → ℂ,
      HasDerivAt (fun s => (U_poly k (p.1, s)).mulVec u)
        (-((rtbcApoly N Λ R k p * U_poly k p).mulVec u)) p.2)
    {i j l : K5Chart} {z : P9Pt}
    (hij : z ∈ C.overlap i j) (hil : z ∈ C.overlap i l)
    (hjl : k5Transition i j z ∈ C.overlap j l) (a b : Fin 6) :
    let G : ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ := fun ε a' b' w' =>
      U_poly a' ((ε, w'), rtbcTauPoly N R a' b' ε w')
    jetTrunc (N + 1) (fun ε => (G ε j l (ft4PolyTransition C.point ε i j z) * G ε i j z) a b) =
      jetTrunc (N + 1) (fun ε => G ε i l z a b) := by
  intro G
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hρ₀ : 0 < ρ₀ := hfit.1
  have hres_pt := hJC.2.2.2.1 C hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  obtain ⟨hX0, hτ0, hXA, _, _, hτA⟩ := rtbc_xpoly_props C d ft14LightConstBundle R hP hGraph hCan
  obtain ⟨hD_open, hD_conv, h0D, h1D, hStepA, hStepA_vel⟩ :=
    rtbc_triple_match_on_D C d R hP hGraph hCG hCan hij hil hjl
  have hStepB := rtbc_triple_hit_cocycle C d R hP hGraph hCG hCan hij hil hjl
  let w : ℂ → P9Pt := fun ε => ft4PolyTransition C.point ε i j z
  let c : ℂ → ℂ := fun ε => strictContactMultiplier C ε i j z
  let τ_ij : ℂ → ℂ := fun ε => rtbcTauPoly N R i j ε z
  let τ_il : ℂ → ℂ := fun ε => rtbcTauPoly N R i l ε z
  let τ_jl : ℂ → ℂ := fun ε => rtbcTauPoly N R j l ε (w ε)
  let u : ℂ → ℂ → ℂ := fun ε θ => τ_ij ε + c ε * (θ * τ_jl ε)
  let s : ℂ → ℂ → ℂ := fun ε θ => θ * τ_jl ε
  let D : Set ℂ := {θ : ℂ | u 0 θ ∈ ball (0 : ℂ) ρ₀ ∧ s 0 θ ∈ ball (0 : ℂ) ρ₀}
  let γ₁ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R i ε z (u ε θ)
  let γ₂ : ℂ → ℂ → MPt := fun ε θ => rtbcXpoly N R j ε (w ε) (s ε θ)
  have hz_chi : z ∈ C.chart i := (hGraph.1.2.1 i j).2 hij
  have hw0_eq : w 0 = k5Transition i j z := hres_pt.2 i j z hij
  have hw0_chj : k5Transition i j z ∈ C.chart j := (hGraph.1.2.1 j l).2 hjl
  have hφ_ij_A : AnalyticAt ℂ w 0 := AnalyticAt.pi fun q => by
    have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hij q
    rw [hCan.2.2.2.2.2.2.2.1] at hpt; exact rtbc2_slice_eps hpt.1
  have hcA : AnalyticAt ℂ c 0 := rtbc2_slice_eps (C_5_7_strict_contact_multiplier_v1.1 C hGraph.1 i j hij)
  have hτijA : AnalyticAt ℂ τ_ij 0 := rtbc2_slice_eps (hτA i j 0 z hij)
  have hτilA : AnalyticAt ℂ τ_il 0 := rtbc2_slice_eps (hτA i l 0 z hil)
  have hτjlA : AnalyticAt ℂ τ_jl 0 :=
    AnalyticAt.comp (g := fun p : ℂ × P9Pt => rtbcTauPoly N R j l p.1 p.2) (f := fun ε => (ε, w ε))
      (hw0_eq.symm ▸ hτA j l 0 _ hjl) (analyticAt_id.prod hφ_ij_A)
  have hτij0_in : τ_ij 0 ∈ ball (0 : ℂ) ρ₀ := by
    dsimp only [τ_ij]; rw [hτ0 i j z hij, mem_ball_zero_iff]; exact hfit.2.2 i j z hij
  have hτil0_in : τ_il 0 ∈ ball (0 : ℂ) ρ₀ := by
    dsimp only [τ_il]; rw [hτ0 i l z hil, mem_ball_zero_iff]; exact hfit.2.2 i l z hil
  have hτjl0_in : τ_jl 0 ∈ ball (0 : ℂ) ρ₀ := by
    dsimp only [τ_jl]; rw [hw0_eq, hτ0 j l _ hjl, mem_ball_zero_iff]; exact hfit.2.2 j l _ hjl
  have huA : ∀ θ : ℂ, AnalyticAt ℂ (fun p : ℂ × ℂ => u p.1 p.2) (0, θ) := fun θ =>
    (AnalyticAt.comp (g := τ_ij) (f := Prod.fst) hτijA analyticAt_fst).fun_add
      ((AnalyticAt.comp (g := c) (f := Prod.fst) hcA analyticAt_fst).fun_mul
        (analyticAt_snd.fun_mul (AnalyticAt.comp (g := τ_jl) (f := Prod.fst) hτjlA analyticAt_fst)))
  have hsA : ∀ θ : ℂ, AnalyticAt ℂ (fun p : ℂ × ℂ => s p.1 p.2) (0, θ) := fun θ =>
    analyticAt_snd.fun_mul (AnalyticAt.comp (g := τ_jl) (f := Prod.fst) hτjlA analyticAt_fst)
  have hγ1A : ∀ θ ∈ D, ∀ m : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => γ₁ p.1 p.2 m) (0, θ) :=
    fun θ hθ m => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i p.1.1 p.1.2 p.2 m)
      (f := fun p : ℂ × ℂ => ((p.1, z), u p.1 p.2)) (hXA i 0 z hz_chi (u 0 θ) hθ.1 m)
      ((analyticAt_fst.prod analyticAt_const).prod (huA θ))
  have hγ2A : ∀ θ ∈ D, ∀ m : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => γ₂ p.1 p.2 m) (0, θ) :=
    fun θ hθ m => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R j p.1.1 p.1.2 p.2 m)
      (f := fun p : ℂ × ℂ => ((p.1, w p.1), s p.1 p.2)) (hw0_eq.symm ▸ hXA j 0 _ hw0_chj (s 0 θ) hθ.2 m)
      ((analyticAt_fst.prod (AnalyticAt.comp (g := w) (f := Prod.fst) hφ_ij_A analyticAt_fst)).prod (hsA θ))
  obtain ⟨U_i, Uinv_i, hUi_tr, hUinviA, _, hUinvi_prop, hUi_eq⟩ :=
    rtbc_poly_transport_eq_ray Λ C d ft14LightConstBundle R hP hGraph hDen hCan U_poly
      hΩ_open hΩ_zero hApolyA hU_ana hU_init hU_ode hz_chi
  let V : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε θ =>
    Uinv_i ε (u ε θ) * U_poly j ((ε, w ε), s ε θ) * U_i ε (τ_ij ε)
  have hUi_2A : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ l' k' : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U_i p.1 p.2 l' k') (0, t) :=
    fun t ht l' k' => hUi_tr.1 t (by rw [hCan.2.2.1]; exact ht) l' k'
  have hUj_A : ∀ θ ∈ D, ∀ l' k' : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U_poly j ((p.1, w p.1), s p.1 p.2) l' k') (0, θ) :=
    fun θ hθ l' k' => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => U_poly j p l' k')
      (f := fun p : ℂ × ℂ => ((p.1, w p.1), s p.1 p.2))
      (hU_ana j l' k' ((0, w 0), s 0 θ) (hw0_eq.symm ▸ hΩ_zero j _ hw0_chj (s 0 θ) hθ.2))
      ((analyticAt_fst.prod (AnalyticAt.comp (g := w) (f := Prod.fst) hφ_ij_A analyticAt_fst)).prod (hsA θ))
  have hUinvi_uA : ∀ θ ∈ D, ∀ l' k' : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv_i p.1 (u p.1 p.2) l' k') (0, θ) :=
    fun θ hθ l' k' => AnalyticAt.comp (g := fun p : ℂ × ℂ => Uinv_i p.1 p.2 l' k')
      (f := fun p : ℂ × ℂ => (p.1, u p.1 p.2)) (hUinviA (u 0 θ) hθ.1 l' k') (analyticAt_fst.prod (huA θ))
  have hUi_τA : ∀ l' k' : Fin 6, AnalyticAt ℂ (fun ε => U_i ε (τ_ij ε) l' k') 0 := fun l' k' =>
    AnalyticAt.comp (g := fun p : ℂ × ℂ => U_i p.1 p.2 l' k') (f := fun ε => (ε, τ_ij ε))
      (hUi_2A _ hτij0_in l' k') (analyticAt_id.prod hτijA)
  have hVA : ∀ θ ∈ D, ∀ l' k' : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => V p.1 p.2 l' k') (0, θ) :=
    fun θ hθ l' k' => Finset.analyticAt_fun_sum Finset.univ fun m₁ _ =>
      (Finset.analyticAt_fun_sum Finset.univ fun m₂ _ =>
        (hUinvi_uA θ hθ l' m₂).fun_mul (hUj_A θ hθ m₂ m₁)).fun_mul
        (AnalyticAt.comp (g := fun ε => U_i ε (τ_ij ε) m₁ k') (f := Prod.fst) (hUi_τA m₁ k') analyticAt_fst)
  have hV0_ev : ∀ l' k' : Fin 6, (fun ε => V ε 0 l' k') =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) l' k' := by
    intro l' k'
    have h1 := (continuousAt_id.prodMk hτijA.continuousAt).eventually (hUinvi_prop (τ_ij 0) hτij0_in)
    have h2 := ((continuousAt_id.prodMk hφ_ij_A.continuousAt).prodMk
      (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
      ((hΩ_open j).mem_nhds (by show ((0, w 0), (0 : ℂ)) ∈ rtbcOmega N Λ R ρ₀ j; rw [hw0_eq]; exact hΩ_zero j _ hw0_chj 0 (mem_ball_self hρ₀)))
    filter_upwards [h1, h2] with ε ⟨hLU, _, _⟩ hΩj
    dsimp only [V, u, s, id] at hLU ⊢
    rw [zero_mul, mul_zero, add_zero, hU_init j ((ε, w ε), 0) hΩj, Matrix.mul_one, hLU]
  have hVd_zero : ∀ θ ∈ D, ∀ l' k' : Fin 6,
      jetTrunc (N + 1) (fun ε => deriv (fun θ' => V ε θ' l' k') θ) = 0 := by
    intro θ hθ l' k'
    let A1 : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε =>
      trConnMat (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z (u ε θ))
        ((c ε * τ_jl ε) • deriv (R.lift.rayPoint ε i z) (u ε θ))
    let A2 : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε =>
      trConnMat (ε * Λ) (R.lift.rawMetric ε) (γ₂ ε θ) (fun a' => deriv (fun θ' => γ₂ ε θ' a') θ)
    have hA1_eq_A2 : ∀ p q : Fin 6, jetTrunc (N + 1) (fun ε => A1 ε p q) = jetTrunc (N + 1) (fun ε => A2 ε p q) := by
      intro p q
      let Y₁ : ℂ → Bool × Index → ℂ := fun ε bi =>
        if bi.1 then (c ε * τ_jl ε) * deriv (R.lift.rayPoint ε i z) (u ε θ) bi.2
        else R.lift.rayPoint ε i z (u ε θ) bi.2
      let Y₂ : ℂ → Bool × Index → ℂ := fun ε bi =>
        if bi.1 then deriv (fun θ' => γ₂ ε θ' bi.2) θ else γ₂ ε θ bi.2
      have hray_tA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a' : Index,
          AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a') (0, t) := fun t ht a' =>
        (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_chi) t (by rw [hCan.2.2.1]; exact ht)).1 a'
      have hX_tA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a' : Index,
          AnalyticAt ℂ (fun v : ℂ × ℂ => rtbcXpoly N R i v.1 z v.2 a') (0, t) := fun t ht a' =>
        AnalyticAt.comp (g := fun v : (ℂ × P9Pt) × ℂ => rtbcXpoly N R i v.1.1 v.1.2 v.2 a')
          (f := fun v : ℂ × ℂ => ((v.1, z), v.2)) (hXA i 0 z hz_chi t ht a')
          ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
      have hu_eps : AnalyticAt ℂ (fun ε => u ε θ) 0 := rtbc2_slice_eps (huA θ)
      have hdray_coord : ∀ a' : Index,
          (fun ε => deriv (R.lift.rayPoint ε i z) (u ε θ) a') =ᶠ[𝓝 (0 : ℂ)]
            fun ε => deriv (fun s' => R.lift.rayPoint ε i z s' a') (u ε θ) := fun a' => by
        have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c' : Index,
            AnalyticAt ℂ (fun s' => R.lift.rayPoint ε i z s' c') (u ε θ) := by
          rw [Filter.eventually_all]; intro c'
          exact ((continuousAt_id.prodMk hu_eps.continuousAt).eventually
            (hray_tA _ hθ.1 c').eventually_analyticAt).mono fun ε hε => rtbc2_slice_snd hε
        exact hev.mono fun ε hε =>
          congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv a'
      have hY1A : AnalyticAt ℂ Y₁ 0 := AnalyticAt.pi fun bi => by
        rcases bi with ⟨b', a'⟩
        cases b' with
        | false =>
          exact AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a')
            (f := fun ε => (ε, u ε θ)) (hray_tA _ hθ.1 a') (analyticAt_id.prod hu_eps)
        | true =>
          exact (hcA.fun_mul hτjlA).fun_mul
            ((AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s' => R.lift.rayPoint v.1 i z s' a') v.2)
              (f := fun ε => (ε, u ε θ)) (hJC.2.1.2.1 (hray_tA _ hθ.1 a')) (analyticAt_id.prod hu_eps)).congr
              (hdray_coord a').symm)
      have hY2A : AnalyticAt ℂ Y₂ 0 := AnalyticAt.pi fun bi => by
        rcases bi with ⟨b', a'⟩
        cases b' with
        | false =>
          exact rtbc2_slice_eps (hγ2A θ hθ a')
        | true =>
          exact rtbc2_slice_eps (hJC.2.1.2.1 (hγ2A θ hθ a'))
      have hjet_Y : jetTruncVec (N + 1) Y₁ = jetTruncVec (N + 1) Y₂ := funext fun bi => by
        rcases bi with ⟨b', a'⟩
        cases b' with
        | false =>
          have h0 := rtbc2_jetTrunc_eq_of_comp_eq (N + 1)
            (F₁ := fun v => R.lift.rayPoint v.1 i z v.2 a') (F₂ := fun v => rtbcXpoly N R i v.1 z v.2 a')
            (hray_tA _ hθ.1 a') (hX_tA _ hθ.1 a') hu_eps
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds hθ.1) fun t _ => (rtbc2_jetTrunc_xpoly N R i z t a').symm)
          exact h0.trans (hStepA θ hθ a')
        | true =>
          have hdγ1_ev : (fun ε => deriv (fun θ' => γ₁ ε θ' a') θ) =ᶠ[𝓝 (0 : ℂ)]
              fun ε => (c ε * τ_jl ε) * deriv (fun s' => rtbcXpoly N R i ε z s' a') (u ε θ) := by
            have hev := (analyticAt_id.prod hu_eps).continuousAt.eventually (hX_tA _ hθ.1 a').eventually_analyticAt
            refine hev.mono fun ε hε => ?_
            dsimp only [γ₁, id] at hε ⊢
            have hd_u : HasDerivAt (u ε) (c ε * τ_jl ε) θ := by
              simpa only [one_mul, mul_assoc] using (((hasDerivAt_id' θ).mul_const (τ_jl ε)).const_mul (c ε)).const_add (τ_ij ε)
            change deriv ((fun s' => rtbcXpoly N R i ε z s' a') ∘ u ε) θ = _
            exact (((rtbc2_slice_snd hε).differentiableAt.hasDerivAt).comp θ hd_u).deriv.trans (mul_comm _ _)
          have h0 := rtbc2_jetTrunc_eq_of_comp_eq (N + 1)
            (F₁ := fun v => deriv (fun s' => R.lift.rayPoint v.1 i z s' a') v.2)
            (F₂ := fun v => deriv (fun s' => rtbcXpoly N R i v.1 z s' a') v.2)
            (hJC.2.1.2.1 (hray_tA _ hθ.1 a')) (hJC.2.1.2.1 (hX_tA _ hθ.1 a')) hu_eps
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds hθ.1) fun t ht =>
              hJC.2.1.2.2.2.1 (N + 1) (F := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a')
                (G := fun v : ℂ × ℂ => rtbcXpoly N R i v.1 z v.2 a') (hray_tA t ht a') (hX_tA t ht a')
                (Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun u' _ => (rtbc2_jetTrunc_xpoly N R i z u' a').symm))
          have hA1 : AnalyticAt ℂ (fun ε => deriv (fun s' => R.lift.rayPoint ε i z s' a') (u ε θ)) 0 :=
            AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s' => R.lift.rayPoint v.1 i z s' a') v.2)
              (f := fun ε => (ε, u ε θ)) (hJC.2.1.2.1 (hray_tA _ hθ.1 a')) (analyticAt_id.prod hu_eps)
          have hA2 : AnalyticAt ℂ (fun ε => deriv (fun s' => rtbcXpoly N R i ε z s' a') (u ε θ)) 0 :=
            AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s' => rtbcXpoly N R i v.1 z s' a') v.2)
              (f := fun ε => (ε, u ε θ)) (hJC.2.1.2.1 (hX_tA _ hθ.1 a')) (analyticAt_id.prod hu_eps)
          have hder_eq : jetTrunc (N + 1) (fun ε => (c ε * τ_jl ε) * deriv (R.lift.rayPoint ε i z) (u ε θ) a') =
              jetTrunc (N + 1) (fun ε => deriv (fun θ' => γ₁ ε θ' a') θ) := by
            rw [rtbc2_jetTrunc_congr (N + 1) hdγ1_ev,
              rtbc2_jetTrunc_mul (N + 1) (hcA.fun_mul hτjlA) (hA1.congr (hdray_coord a').symm),
              rtbc2_jetTrunc_mul (N + 1) (hcA.fun_mul hτjlA) hA2,
              rtbc2_jetTrunc_congr (N + 1) (hdray_coord a'), h0]
          exact hder_eq.trans (hStepA_vel θ hθ a')
      have hy0_in : R.lift.rayPoint 0 i z (u 0 θ) ∈ ball (0 : MPt) r_pt :=
        (hJC.2.2.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan hz_chi hθ.1).2
      let F : ℂ × (Bool × Index → ℂ) → ℂ := fun v =>
        trConnMat (v.1 * Λ) (R.lift.rawMetric v.1) (fun a' => v.2 (false, a')) (fun a' => v.2 (true, a')) p q
      have hFA : AnalyticAt ℂ F (0, Y₁ 0) := by
        have hgA := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hy0_in)).2
        have hF0 := rtbc_trConnMat_joint_analyticAt Λ R.lift.rawMetric hgA
          (rtbc_rawMetric_det_ne_zero C d ft14LightConstBundle R hDen hCan hy0_in) p q
          (v₀ := fun a' => Y₁ 0 (true, a'))
        exact AnalyticAt.comp
          (g := fun v : ℂ × (MPt × MPt) => trConnMat (v.1 * Λ) (R.lift.rawMetric v.1) v.2.1 v.2.2 p q)
          (f := fun v : ℂ × (Bool × Index → ℂ) => (v.1, (fun a' => v.2 (false, a'), fun a' => v.2 (true, a'))))
          hF0 (analyticAt_fst.prod
            ((AnalyticAt.pi fun a' => AnalyticAt.comp (g := fun y : Bool × Index → ℂ => y (false, a'))
              (f := Prod.snd) ((ContinuousLinearMap.proj (false, a') : (Bool × Index → ℂ) →L[ℂ] ℂ).analyticAt _)
              analyticAt_snd).prod
             (AnalyticAt.pi fun a' => AnalyticAt.comp (g := fun y : Bool × Index → ℂ => y (true, a'))
              (f := Prod.snd) ((ContinuousLinearMap.proj (true, a') : (Bool × Index → ℂ) →L[ℂ] ℂ).analyticAt _)
              analyticAt_snd)))
      exact C_6_jet_multivariate_comp_inner (Bool × Index) (N + 1) F Y₁ Y₂ hY1A hY2A hFA hjet_Y
    have hev_dV : (fun ε => deriv (fun θ' => V ε θ' l' k') θ) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (Uinv_i ε (u ε θ) * (A1 ε - A2 ε) * U_poly j ((ε, w ε), s ε θ) * U_i ε (τ_ij ε)) l' k' := by
      have h1 := (continuousAt_id.prodMk (rtbc2_slice_eps (huA θ)).continuousAt).eventually (hUinvi_prop (u 0 θ) hθ.1)
      have h2 := ((continuousAt_id.prodMk hφ_ij_A.continuousAt).prodMk (rtbc2_slice_eps (hsA θ)).continuousAt).eventually
        ((hΩ_open j).mem_nhds (by show ((0, w 0), s 0 θ) ∈ rtbcOmega N Λ R ρ₀ j; rw [hw0_eq]; exact hΩ_zero j _ hw0_chj (s 0 θ) hθ.2))
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ a' : Index, AnalyticAt ℂ (fun s' => rtbcXpoly N R j ε (w ε) s' a') (s ε θ) := by
        rw [Filter.eventually_all]; intro a'
        have hXj_at : AnalyticAt ℂ (fun p : (ℂ × P9Pt) × ℂ => rtbcXpoly N R j p.1.1 p.1.2 p.2 a') ((0, w 0), s 0 θ) := by
          rw [hw0_eq]; exact hXA j 0 _ hw0_chj (s 0 θ) hθ.2 a'
        exact (((continuousAt_id.prodMk hφ_ij_A.continuousAt).prodMk (rtbc2_slice_eps (hsA θ)).continuousAt).eventually
          hXj_at.eventually_analyticAt).mono fun ε hε => rtbc2_slice_snd hε
      filter_upwards [h1, h2, h3] with ε ⟨_, _, hUi_d⟩ hΩj hXj_s
      have hd_u : HasDerivAt (u ε) (c ε * τ_jl ε) θ := by
        simpa only [one_mul, mul_assoc] using (((hasDerivAt_id' θ).mul_const (τ_jl ε)).const_mul (c ε)).const_add (τ_ij ε)
      have hd_s : HasDerivAt (s ε) (τ_jl ε) θ := by
        simpa only [one_mul] using (hasDerivAt_id' θ).mul_const (τ_jl ε)
      have hd_Uinv : ∀ p q : Fin 6, HasDerivAt (fun θ' => Uinv_i ε (u ε θ') p q)
          ((Uinv_i ε (u ε θ) * A1 ε) p q) θ := fun p q => by
        refine ((hUi_d p q).comp θ hd_u).congr_deriv ?_
        dsimp only [A1, id]
        rw [rtbc_trConnMat_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        ring
      have hd_Uj : ∀ p q : Fin 6, HasDerivAt (fun θ' => U_poly j ((ε, w ε), s ε θ') p q)
          (-((A2 ε * U_poly j ((ε, w ε), s ε θ)) p q)) θ := fun p q => by
        have hode_q := rtbc_hasDerivAt_pi_apply (hU_ode j ((ε, w ε), s ε θ) hΩj (Pi.single q 1)) p
        have hfun_eq : (fun s' => (U_poly j ((ε, w ε), s')).mulVec (Pi.single q 1) p) =
            fun s' => U_poly j ((ε, w ε), s') p q := funext fun s' => by simp
        rw [hfun_eq] at hode_q
        refine (hode_q.comp θ hd_s).congr_deriv ?_
        have hvel_eq : (fun a' => deriv (fun θ' => γ₂ ε θ' a') θ) =
            τ_jl ε • deriv (rtbcXpoly N R j ε (w ε)) (s ε θ) := funext fun a' => by
          have hd_a := (((hXj_s a').differentiableAt.hasDerivAt).comp θ hd_s).deriv
          have hpi := congrFun (hJC.2.1.1 fun c' => (hXj_s c').differentiableAt.hasDerivAt).deriv a'
          rw [Pi.smul_apply, smul_eq_mul, hpi]
          change deriv ((fun s' => rtbcXpoly N R j ε (w ε) s' a') ∘ s ε) θ = _
          rw [hd_a, mul_comm]
        have hA2_eq : A2 ε = τ_jl ε • rtbcApoly N Λ R j ((ε, w ε), s ε θ) := by
          dsimp only [A2, rtbcApoly, γ₂]; rw [hvel_eq, rtbc_trConnMat_smul]
        rw [hA2_eq, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hd_V : HasDerivAt (fun θ' => V ε θ' l' k')
          (∑ m₁ : Fin 6, (∑ m₂ : Fin 6,
            ((Uinv_i ε (u ε θ) * A1 ε) l' m₂ * U_poly j ((ε, w ε), s ε θ) m₂ m₁ +
             Uinv_i ε (u ε θ) l' m₂ * (-((A2 ε * U_poly j ((ε, w ε), s ε θ)) m₂ m₁)))) *
            U_i ε (τ_ij ε) m₁ k') θ := by
        change HasDerivAt (fun θ' => ∑ m₁ : Fin 6, (∑ m₂ : Fin 6,
            Uinv_i ε (u ε θ') l' m₂ * U_poly j ((ε, w ε), s ε θ') m₂ m₁) * U_i ε (τ_ij ε) m₁ k') _ θ
        exact HasDerivAt.fun_sum fun m₁ _ =>
          (HasDerivAt.fun_sum fun m₂ _ => (hd_Uinv l' m₂).fun_mul (hd_Uj m₂ m₁)).mul_const _
      rw [hd_V.deriv]
      have hmat : (Uinv_i ε (u ε θ) * (A1 ε - A2 ε) * U_poly j ((ε, w ε), s ε θ) * U_i ε (τ_ij ε)) l' k' =
          ((Uinv_i ε (u ε θ) * A1 ε * U_poly j ((ε, w ε), s ε θ) -
            Uinv_i ε (u ε θ) * (A2 ε * U_poly j ((ε, w ε), s ε θ))) * U_i ε (τ_ij ε)) l' k' := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (Uinv_i ε (u ε θ)) (A2 ε)]
      rw [hmat]
      symm
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m₁ _ => congrArg (· * _) ?_
      rw [Matrix.sub_apply]
      change (∑ m₂ : Fin 6, (Uinv_i ε (u ε θ) * A1 ε) l' m₂ * U_poly j ((ε, w ε), s ε θ) m₂ m₁) -
          (∑ m₂ : Fin 6, Uinv_i ε (u ε θ) l' m₂ * (A2 ε * U_poly j ((ε, w ε), s ε θ)) m₂ m₁) = _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m₂ _ => by ring
    have hA1A : ∀ p q : Fin 6, AnalyticAt ℂ (fun ε => A1 ε p q) 0 := fun p q => by
      have hy0_in := (hJC.2.2.2.2.2.2.2.2.1 C d ft14LightConstBundle R hGraph hCan hz_chi hθ.1).2
      have hgA := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hy0_in)).2
      have hu_eps := rtbc2_slice_eps (huA θ)
      have hrayA : ∀ a' : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a') (0, u 0 θ) :=
        fun a' => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_chi) (u 0 θ) (by rw [hCan.2.2.1]; exact hθ.1)).1 a'
      have hxA : AnalyticAt ℂ (fun ε => R.lift.rayPoint ε i z (u ε θ)) 0 := AnalyticAt.pi fun a' =>
        AnalyticAt.comp (g := fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a') (f := fun ε => (ε, u ε θ))
          (hrayA a') (analyticAt_id.prod hu_eps)
      have hvA : AnalyticAt ℂ (fun ε => (c ε * τ_jl ε) • deriv (R.lift.rayPoint ε i z) (u ε θ)) 0 := AnalyticAt.pi fun a' => by
        have hd_coord : (fun ε => deriv (R.lift.rayPoint ε i z) (u ε θ) a') =ᶠ[𝓝 (0 : ℂ)]
            fun ε => deriv (fun s' => R.lift.rayPoint ε i z s' a') (u ε θ) := by
          have hev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ c' : Index, AnalyticAt ℂ (fun s' => R.lift.rayPoint ε i z s' c') (u ε θ) := by
            rw [Filter.eventually_all]; intro c'
            exact ((continuousAt_id.prodMk hu_eps.continuousAt).eventually
              (hrayA c').eventually_analyticAt).mono fun ε hε => rtbc2_slice_snd hε
          exact hev.mono fun ε hε => congrFun (hJC.2.1.1 fun c' => (hε c').differentiableAt.hasDerivAt).deriv a'
        exact (hcA.fun_mul hτjlA).fun_mul
          ((AnalyticAt.comp (g := fun v : ℂ × ℂ => deriv (fun s' => R.lift.rayPoint v.1 i z s' a') v.2)
            (f := fun ε => (ε, u ε θ)) (hJC.2.1.2.1 (hrayA a')) (analyticAt_id.prod hu_eps)).congr hd_coord.symm)
      exact AnalyticAt.comp (g := fun v : ℂ × (MPt × MPt) => trConnMat (v.1 * Λ) (R.lift.rawMetric v.1) v.2.1 v.2.2 p q)
        (f := fun ε => (ε, (R.lift.rayPoint ε i z (u ε θ), (c ε * τ_jl ε) • deriv (R.lift.rayPoint ε i z) (u ε θ))))
        (rtbc_trConnMat_joint_analyticAt Λ R.lift.rawMetric hgA
          (rtbc_rawMetric_det_ne_zero C d ft14LightConstBundle R hDen hCan hy0_in) p q)
        (analyticAt_id.prod (hxA.prod hvA))
    have hA2A : ∀ p q : Fin 6, AnalyticAt ℂ (fun ε => A2 ε p q) 0 := fun p q => by
      have hy0_in : γ₂ 0 θ ∈ ball (0 : MPt) r_pt := by
        dsimp only [γ₂]; rw [hw0_eq, hX0 j _ hw0_chj (s 0 θ) hθ.2]; exact hJC.2.2.2.2.2.2.2.1 hfit hw0_chj hθ.2
      have hgA := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hy0_in)).2
      exact AnalyticAt.comp (g := fun v : ℂ × (MPt × MPt) => trConnMat (v.1 * Λ) (R.lift.rawMetric v.1) v.2.1 v.2.2 p q)
        (f := fun ε => (ε, (γ₂ ε θ, fun a' => deriv (fun θ' => γ₂ ε θ' a') θ)))
        (rtbc_trConnMat_joint_analyticAt Λ R.lift.rawMetric hgA
          (rtbc_rawMetric_det_ne_zero C d ft14LightConstBundle R hDen hCan hy0_in) p q)
        (analyticAt_id.prod
          ((AnalyticAt.pi fun a' => rtbc2_slice_eps (hγ2A θ hθ a')).prod
           (AnalyticAt.pi fun a' => rtbc2_slice_eps (hJC.2.1.2.1 (hγ2A θ hθ a')))))
    rw [rtbc2_jetTrunc_congr (N + 1) hev_dV]
    have hprod_rw : (fun ε => (Uinv_i ε (u ε θ) * (A1 ε - A2 ε) * U_poly j ((ε, w ε), s ε θ) * U_i ε (τ_ij ε)) l' k') =
        fun ε => ∑ m₁ : Fin 6, ∑ m₂ : Fin 6, ∑ m₃ : Fin 6,
          (Uinv_i ε (u ε θ) l' m₃ * (A1 ε m₃ m₂ - A2 ε m₃ m₂)) *
            (U_poly j ((ε, w ε), s ε θ) m₂ m₁ * U_i ε (τ_ij ε) m₁ k') := funext fun ε => by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
        Finset.sum_congr rfl fun m₃ _ => by ring
    rw [hprod_rw, rtbc2_jetTrunc_sum (N + 1) Finset.univ _ fun m₁ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun m₂ _ =>
        Finset.analyticAt_fun_sum Finset.univ fun m₃ _ =>
          ((rtbc2_slice_eps (hUinvi_uA θ hθ l' m₃)).fun_mul ((hA1A m₃ m₂).fun_sub (hA2A m₃ m₂))).fun_mul
            ((rtbc2_slice_eps (hUj_A θ hθ m₂ m₁)).fun_mul (hUi_τA m₁ k'))]
    refine Finset.sum_eq_zero fun m₁ _ => ?_
    rw [rtbc2_jetTrunc_sum (N + 1) Finset.univ _ fun m₂ _ =>
      Finset.analyticAt_fun_sum Finset.univ fun m₃ _ =>
        ((rtbc2_slice_eps (hUinvi_uA θ hθ l' m₃)).fun_mul ((hA1A m₃ m₂).fun_sub (hA2A m₃ m₂))).fun_mul
          ((rtbc2_slice_eps (hUj_A θ hθ m₂ m₁)).fun_mul (hUi_τA m₁ k'))]
    refine Finset.sum_eq_zero fun m₂ _ => ?_
    rw [rtbc2_jetTrunc_sum (N + 1) Finset.univ _ fun m₃ _ =>
      ((rtbc2_slice_eps (hUinvi_uA θ hθ l' m₃)).fun_mul ((hA1A m₃ m₂).fun_sub (hA2A m₃ m₂))).fun_mul
        ((rtbc2_slice_eps (hUj_A θ hθ m₂ m₁)).fun_mul (hUi_τA m₁ k'))]
    refine Finset.sum_eq_zero fun m₃ _ => ?_
    rw [rtbc2_jetTrunc_mul (N + 1)
          ((rtbc2_slice_eps (hUinvi_uA θ hθ l' m₃)).fun_mul ((hA1A m₃ m₂).fun_sub (hA2A m₃ m₂)))
          ((rtbc2_slice_eps (hUj_A θ hθ m₂ m₁)).fun_mul (hUi_τA m₁ k')),
        rtbc2_jetTrunc_mul (N + 1) (rtbc2_slice_eps (hUinvi_uA θ hθ l' m₃)) ((hA1A m₃ m₂).fun_sub (hA2A m₃ m₂)),
        rtbc2_jetTrunc_sub (N + 1) (hA1A m₃ m₂) (hA2A m₃ m₂),
        hA1_eq_A2 m₃ m₂, sub_self, mul_zero, zero_mul]
  have hV1_eq : ∀ l' k' : Fin 6,
      jetTrunc (N + 1) (fun ε => V ε 1 l' k') = jetTrunc (N + 1) (fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) l' k') := by
    intro l' k'
    have h0 := rtbc_jetTrunc_const_on_open_preconnected (N + 1) hD_open hD_conv.isPreconnected h0D
      (F := fun p => V p.1 p.2 l' k' - (1 : Matrix (Fin 6) (Fin 6) ℂ) l' k')
      (fun θ hθ => (hVA θ hθ l' k').fun_sub analyticAt_const)
      (by
        rw [rtbc2_jetTrunc_sub (N + 1) (rtbc2_slice_eps (hVA 0 h0D l' k')) analyticAt_const,
          rtbc2_jetTrunc_congr (N + 1) (hV0_ev l' k'), sub_self])
      (fun θ hθ => by
        have hev : (fun ε => deriv (fun θ' => V ε θ' l' k' - (1 : Matrix (Fin 6) (Fin 6) ℂ) l' k') θ) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => deriv (fun θ' => V ε θ' l' k') θ :=
          ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => θ) 0)).eventually
            (hVA θ hθ l' k').eventually_analyticAt).mono fun ε hε =>
              ((rtbc2_slice_snd hε).differentiableAt.hasDerivAt.sub_const _).deriv
        rw [rtbc2_jetTrunc_congr (N + 1) hev]; exact hVd_zero θ hθ l' k')
      1 h1D
    rw [rtbc2_jetTrunc_sub (N + 1) (rtbc2_slice_eps (hVA 1 h1D l' k')) analyticAt_const] at h0
    exact sub_eq_zero.1 h0
  have hmul_eq : jetTrunc (N + 1) (fun ε => (U_poly j ((ε, w ε), τ_jl ε) * U_i ε (τ_ij ε)) a b) =
      jetTrunc (N + 1) (fun ε => U_i ε (u ε 1) a b) := by
    have hev_left : (fun ε => (U_poly j ((ε, w ε), τ_jl ε) * U_i ε (τ_ij ε)) a b) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (U_i ε (u ε 1) * V ε 1) a b := by
      have h1 := (continuousAt_id.prodMk (rtbc2_slice_eps (huA 1)).continuousAt).eventually (hUinvi_prop (u 0 1) h1D.1)
      refine h1.mono fun ε ⟨_, hRU, _⟩ => ?_
      dsimp only [V, s, id] at hRU ⊢
      rw [one_mul, ← Matrix.mul_assoc (U_i ε (u ε 1)), ← Matrix.mul_assoc (U_i ε (u ε 1)), hRU, Matrix.one_mul]
    have hUi_u1A : ∀ k' : Fin 6, AnalyticAt ℂ (fun ε => U_i ε (u ε 1) a k') 0 := fun k' =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => U_i p.1 p.2 a k') (f := fun ε => (ε, u ε 1))
        (hUi_2A _ h1D.1 a k') (analyticAt_id.prod (rtbc2_slice_eps (huA 1)))
    rw [rtbc2_jetTrunc_congr (N + 1) hev_left]
    simp only [Matrix.mul_apply]
    rw [rtbc2_jetTrunc_sum (N + 1) Finset.univ _ fun k' _ =>
      (hUi_u1A k').fun_mul (rtbc2_slice_eps (hVA 1 h1D k' b))]
    have hsum : ∑ k' : Fin 6, jetTrunc (N + 1) (fun ε => U_i ε (u ε 1) a k' * V ε 1 k' b) =
        ∑ k' : Fin 6, jetTrunc (N + 1) (fun ε => U_i ε (u ε 1) a k' * (1 : Matrix (Fin 6) (Fin 6) ℂ) k' b) :=
      Finset.sum_congr rfl fun k' _ => by
        rw [rtbc2_jetTrunc_mul (N + 1) (hUi_u1A k') (rtbc2_slice_eps (hVA 1 h1D k' b)),
            rtbc2_jetTrunc_mul (N + 1) (hUi_u1A k') analyticAt_const, hV1_eq k' b]
    rw [hsum, ← rtbc2_jetTrunc_sum (N + 1) Finset.univ _ fun k' _ => (hUi_u1A k').fun_mul analyticAt_const]
    have heq1 : (fun ε => ∑ k' : Fin 6, U_i ε (u ε 1) a k' * (1 : Matrix (Fin 6) (Fin 6) ℂ) k' b) =
        fun ε => U_i ε (u ε 1) a b := funext fun ε => by simp [Matrix.one_apply]
    rw [heq1]
  have hLHS_G : jetTrunc (N + 1) (fun ε => (G ε j l (w ε) * G ε i j z) a b) =
      jetTrunc (N + 1) (fun ε => (U_poly j ((ε, w ε), τ_jl ε) * U_i ε (τ_ij ε)) a b) := by
    have hGij_eq : ∀ k' : Fin 6, jetTrunc (N + 1) (fun ε => G ε i j z k' b) =
        jetTrunc (N + 1) (fun ε => U_i ε (τ_ij ε) k' b) := fun k' => by
      have hUp2 : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => U_poly i ((p.1, z), p.2) k' b) (0, t) :=
        fun t ht => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => U_poly i p k' b)
          (f := fun p : ℂ × ℂ => ((p.1, z), p.2))
          (hU_ana i k' b ((0, z), t) (hΩ_zero i z hz_chi t ht))
          ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
      exact rtbc2_jetTrunc_eq_of_comp_eq (N + 1)
        (F₁ := fun p => U_poly i ((p.1, z), p.2) k' b) (F₂ := fun p => U_i p.1 p.2 k' b)
        (hUp2 _ hτij0_in) (hUi_2A _ hτij0_in k' b) hτijA
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτij0_in) fun t ht => hUi_eq t ht k' b)
    have hGjlA : ∀ k' : Fin 6, AnalyticAt ℂ (fun ε => G ε j l (w ε) a k') 0 := fun k' =>
      AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => U_poly j p a k')
        (f := fun ε => ((ε, w ε), τ_jl ε))
        (hU_ana j a k' ((0, w 0), τ_jl 0) (hw0_eq.symm ▸ hΩ_zero j _ hw0_chj _ hτjl0_in))
        ((analyticAt_id.prod hφ_ij_A).prod hτjlA)
    have hGijA : ∀ k' : Fin 6, AnalyticAt ℂ (fun ε => G ε i j z k' b) 0 := fun k' =>
      AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => U_poly i p k' b)
        (f := fun ε => ((ε, z), τ_ij ε))
        (hU_ana i k' b ((0, z), τ_ij 0) (hΩ_zero i z hz_chi _ hτij0_in))
        ((analyticAt_id.prod analyticAt_const).prod hτijA)
    simp only [Matrix.mul_apply]
    rw [rtbc2_jetTrunc_sum (N + 1) Finset.univ _ fun k' _ => (hGjlA k').fun_mul (hGijA k'),
        rtbc2_jetTrunc_sum (N + 1) Finset.univ _ fun k' _ => (hGjlA k').fun_mul (hUi_τA k' b)]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [rtbc2_jetTrunc_mul (N + 1) (hGjlA k') (hGijA k'),
        rtbc2_jetTrunc_mul (N + 1) (hGjlA k') (hUi_τA k' b), hGij_eq k']
  have hRHS_G : jetTrunc (N + 1) (fun ε => U_i ε (u ε 1) a b) =
      jetTrunc (N + 1) (fun ε => G ε i l z a b) := by
    have h1 : jetTrunc (N + 1) (fun ε => U_i ε (u ε 1) a b) =
        jetTrunc (N + 1) (fun ε => U_i ε (τ_il ε) a b) :=
      C_6_jet_multivariate_comp_inner (Fin 1) (N + 1)
        (fun q : ℂ × (Fin 1 → ℂ) => U_i q.1 (q.2 0) a b)
        (fun ε _ => u ε 1) (fun ε _ => τ_il ε)
        (AnalyticAt.pi fun _ => rtbc2_slice_eps (huA 1)) (AnalyticAt.pi fun _ => hτilA)
        (AnalyticAt.comp (g := fun p : ℂ × ℂ => U_i p.1 p.2 a b)
          (f := fun q : ℂ × (Fin 1 → ℂ) => (q.1, q.2 0)) (hUi_2A _ h1D.1 a b)
          (analyticAt_fst.prod (AnalyticAt.comp (g := fun y : Fin 1 → ℂ => y 0) (f := Prod.snd)
            ((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _) analyticAt_snd)))
        (funext fun _ => hStepB)
    have h2 : jetTrunc (N + 1) (fun ε => U_i ε (τ_il ε) a b) =
        jetTrunc (N + 1) (fun ε => G ε i l z a b) := by
      have hUp2 : ∀ t ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => U_poly i ((p.1, z), p.2) a b) (0, t) :=
        fun t ht => AnalyticAt.comp (g := fun p : (ℂ × P9Pt) × ℂ => U_poly i p a b)
          (f := fun p : ℂ × ℂ => ((p.1, z), p.2))
          (hU_ana i a b ((0, z), t) (hΩ_zero i z hz_chi t ht))
          ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
      exact rtbc2_jetTrunc_eq_of_comp_eq (N + 1)
        (F₁ := fun p => U_i p.1 p.2 a b) (F₂ := fun p => U_poly i ((p.1, z), p.2) a b)
        (hUi_2A _ hτil0_in a b) (hUp2 _ hτil0_in) hτilA
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hτil0_in) fun t ht => (hUi_eq t ht a b).symm)
    exact h1.trans h2
  exact hLHS_G.trans (hmul_eq.trans hRHS_G)

/-! ### Step 4: Main Stage 3B Part 2 Theorem -/

/-- Stage 3B Part 2 main theorem: constructs a jointly analytic 6×6 canonical standard tractor
transition bundle `G` on every overlap of a canonical readout `R`, agreeing modulo `ε^(N+2)` with
the per-ray parallel transport `U_z(hitTime)` and satisfying both the diagonal identity
`G_{ii} ≡ 1` and the triple-overlap cocycle `G_{jl}(φ_{ij}) G_{ij} ≡ G_{il}` modulo `ε^(N+2)`. -/
private theorem strict_exists_analytic_bundle_transport [BundleCocHyp T_5_4_strict_ray_tractor_transport_v1] [BundleCocHyp T_5_7_strict_contact_multiplier_v1] [BundleCocHyp T_4_2_tractor_linear] [BundleCocHyp T_holo_linear_ode_star] [BundleCocHyp T_holo_osgood] [BundleCocHyp T_5_ft14_step_jet_calculus_v1] [BundleCocHyp T_5_moser_local_moving_contact_v1] [BundleCocHyp T_5_1_flat_transition_analytic_at] [BundleCocHyp T_5_jet_coeff_basic] [BundleCocHyp T_6_amp_coeff_spatial_deriv] [BundleCocHyp T_6_jet_coeff_trunc_formula] [BundleCocHyp T_6_jet_multivariate_comp_inner] [BundleCocHyp T_6_jet_trunc_residue] [BundleCocHyp T_5_flat_charts_cocycle] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (R : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCG : ∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i))
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d ft14LightConstBundle R) :
    ∃ G : ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ,
      (∀ i j, ∀ z ∈ C.overlap i j, ∀ a b : Fin 6,
        AnalyticAt ℂ (fun v : ℂ × P9Pt => G v.1 i j v.2 a b) (0, z)) ∧
      (∀ i j, ∀ z ∈ C.overlap i j,
        ∃ (U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ),
          IsSourceRayTractorTransport Λ R i z U ∧
          (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) ∧
          (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) ∧
          (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
            Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
            ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
              ((Uinv p.1 p.2 * trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
                (deriv (R.lift.rayPoint p.1 i z) p.2)) a b) p.2) ∧
          ∀ a b : Fin 6,
            jetTrunc (N + 1) (fun ε => G ε i j z a b) =
              jetTrunc (N + 1) (fun ε => U ε (R.lift.hitTime ε i j z) a b)) ∧
      (∀ i, ∀ z ∈ C.chart i, ∀ a b : Fin 6,
        jetTrunc (N + 1) (fun ε => G ε i i z a b) =
          jetTrunc (N + 1) (fun _ => (1 : Matrix (Fin 6) (Fin 6) ℂ) a b)) ∧
      (∀ i j l, ∀ z ∈ C.overlap i j, z ∈ C.overlap i l → k5Transition i j z ∈ C.overlap j l →
        ∀ a b : Fin 6,
          jetTrunc (N + 1) (fun ε => (G ε j l (ft4PolyTransition C.point ε i j z) * G ε i j z) a b) =
            jetTrunc (N + 1) (fun ε => G ε i l z a b)) := by
  obtain ⟨hΩ_open, hΩ_zero, hApolyA, U_poly, hU_ana, hU_init, hU_ode⟩ :=
    rtbc_poly_transport_exists Λ C d ft14LightConstBundle R hP hGraph hDen hCan
  obtain ⟨hAna, hRay, hDiag⟩ :=
    rtbc_bundle_transport_diag Λ C d ft14LightConstBundle R hP hGraph hDen hCan U_poly
      hΩ_open hΩ_zero hApolyA hU_ana hU_init hU_ode
  exact ⟨fun ε i j z => U_poly i ((ε, z), rtbcTauPoly N R i j ε z), hAna, hRay, hDiag,
    fun i j l z hij hil hjl a b =>
      rtbc_triple_transport_cocycle Λ C d R hP hGraph hCG hDen hCan U_poly
        hΩ_open hΩ_zero hApolyA hU_ana hU_init hU_ode hij hil hjl a b⟩



@[expose] public section

theorem S_5_4_strict_bundle_transport_cocycle_v1_v1
    (h_1 : T_5_4_strict_ray_tractor_transport_v1)
    (h_2 : T_5_7_strict_contact_multiplier_v1)
    (h_3 : T_4_2_tractor_linear)
    (h_4 : T_holo_linear_ode_star)
    (h_5 : T_holo_osgood)
    (h_6 : T_5_ft14_step_jet_calculus_v1)
    (h_7 : T_5_moser_local_moving_contact_v1)
    (h_8 : T_5_1_flat_transition_analytic_at)
    (h_9 : T_5_jet_coeff_basic)
    (h_10 : T_6_amp_coeff_spatial_deriv)
    (h_11 : T_6_jet_coeff_trunc_formula)
    (h_12 : T_6_jet_multivariate_comp_inner)
    (h_13 : T_6_jet_trunc_residue)
    (h_14 : T_5_flat_charts_cocycle) :
    T_5_4_strict_bundle_transport_cocycle_v1 := by
  have : BundleCocHyp T_5_4_strict_ray_tractor_transport_v1 := ⟨h_1⟩
  have : BundleCocHyp T_5_7_strict_contact_multiplier_v1 := ⟨h_2⟩
  have : BundleCocHyp T_4_2_tractor_linear := ⟨h_3⟩
  have : BundleCocHyp T_holo_linear_ode_star := ⟨h_4⟩
  have : BundleCocHyp T_holo_osgood := ⟨h_5⟩
  have : BundleCocHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_6⟩
  have : BundleCocHyp T_5_moser_local_moving_contact_v1 := ⟨h_7⟩
  have : BundleCocHyp T_5_1_flat_transition_analytic_at := ⟨h_8⟩
  have : BundleCocHyp T_5_jet_coeff_basic := ⟨h_9⟩
  have : BundleCocHyp T_6_amp_coeff_spatial_deriv := ⟨h_10⟩
  have : BundleCocHyp T_6_jet_coeff_trunc_formula := ⟨h_11⟩
  have : BundleCocHyp T_6_jet_multivariate_comp_inner := ⟨h_12⟩
  have : BundleCocHyp T_6_jet_trunc_residue := ⟨h_13⟩
  have : BundleCocHyp T_5_flat_charts_cocycle := ⟨h_14⟩
  exact ⟨rtbc_jetTrunc_const_on_open_preconnected,
    strict_exists_analytic_bundle_transport⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
