module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_ray_tractor_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_form_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_optical_ode_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_5_4_strict_ray_tractor_transport_v1` (Section 5, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Set Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse analyticAt_connection connection_torsion_free)
open ActualCoordinateCalculus
open ActualSpinTaylor (coordPartial_eq_fderiv)
open scoped Topology BigOperators

private class RayTransHyp (P : Prop) : Prop where
  out : P

private abbrev C_4_2_tractor_const_data [h : RayTransHyp T_4_2_tractor_const_data] : T_4_2_tractor_const_data := h.out
private abbrev C_4_2_tractor_linear [h : RayTransHyp T_4_2_tractor_linear] : T_4_2_tractor_linear := h.out
private abbrev C_4_tractor_form_parallel [h : RayTransHyp T_4_tractor_form_parallel] : T_4_tractor_form_parallel := h.out
private abbrev C_holo_linear_ode_star [h : RayTransHyp T_holo_linear_ode_star] : T_holo_linear_ode_star := h.out
private abbrev C_holo_osgood [h : RayTransHyp T_holo_osgood] : T_holo_osgood := h.out
private abbrev C_5_ft14_step_jet_calculus_v1 [h : RayTransHyp T_5_ft14_step_jet_calculus_v1] : T_5_ft14_step_jet_calculus_v1 := h.out
private abbrev C_5_ft14_step_optical_ode_v1 [h : RayTransHyp T_5_ft14_step_optical_ode_v1] : T_5_ft14_step_optical_ode_v1 := h.out

private theorem rgt_hasDerivAt_pi_apply {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} {f' : ι → ℂ} {t : ℂ}
    (hf : HasDerivAt f f' t) (k : ι) :
    HasDerivAt (fun s => f s k) (f' k) t :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) k).hasFDerivAt.comp_hasDerivAt t hf

/-! ### Section 1: Elementary calculus and matrix helpers -/

private theorem rgt_slice_eps {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ × E → F} {x : E} (hf : AnalyticAt ℂ f (0, x)) :
    AnalyticAt ℂ (fun ε => f (ε, x)) 0 :=
  AnalyticAt.comp (g := f) (f := fun ε : ℂ => (ε, x)) hf (analyticAt_id.prod analyticAt_const)

private theorem rgt_slice_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E × ℂ → F} {q : E} {t : ℂ} (hf : AnalyticAt ℂ f (q, t)) :
    AnalyticAt ℂ (fun s => f (q, s)) t :=
  AnalyticAt.comp (g := f) (f := fun s : ℂ => (q, s)) hf (analyticAt_const.prod analyticAt_id)

private theorem rgt_slice_space {F : ℂ × MPt → ℂ} {ε : ℂ} {x : MPt}
    (hF : AnalyticAt ℂ F (ε, x)) :
    AnalyticAt ℂ (fun y => F (ε, y)) x :=
  AnalyticAt.comp (g := F) (f := fun y : MPt => (ε, y)) hF (analyticAt_const.prod analyticAt_id)

private theorem rgt_param_coordPartial_analyticAt {F : ℂ × MPt → ℂ} {p₀ : ℂ × MPt}
    (hF : AnalyticAt ℂ F p₀) (a : Index) :
    AnalyticAt ℂ (fun p : ℂ × MPt => coordPartial a (fun y => F (p.1, y)) p.2) p₀ := by
  let ev : (ℂ × MPt →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : MPt))
  have hlin : AnalyticAt ℂ (fun p : ℂ × MPt => fderiv ℂ F p ((0 : ℂ), Pi.single a (1 : ℂ))) p₀ :=
    AnalyticAt.comp (g := ev) (f := fderiv ℂ F) (ev.analyticAt _) hF.fderiv
  refine hlin.congr ?_
  filter_upwards [hF.eventually_analyticAt] with p hp
  have hcomp : HasFDerivAt (fun y => F (p.1, y))
      ((fderiv ℂ F p).comp ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ MPt))) p.2 :=
    hp.differentiableAt.hasFDerivAt.comp p.2 ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [coordPartial_eq_fderiv _ p.2 hcomp.differentiableAt a, hcomp.fderiv]
  rfl

private theorem rgt_chain_deriv_ray {f : MPt → ℂ} {x : ℂ → MPt} {t : ℂ}
    (hf : DifferentiableAt ℂ f (x t)) (hx : DifferentiableAt ℂ x t) :
    HasDerivAt (fun s => f (x s)) (∑ a : Index, coordPartial a f (x t) * deriv x t a) t := by
  have hcomp : HasDerivAt (fun s => f (x s)) (fderiv ℂ f (x t) (deriv x t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  refine hcomp.congr_deriv ?_
  rw [clm_apply_coordinate_sum (fderiv ℂ f (x t)) (deriv x t)]
  refine Finset.sum_congr rfl fun a _ => by rw [coordPartial_eq_fderiv f (x t) hf a]

private theorem rgt_coordPartial_matInv (g : MetricField) (x : MPt)
    (hg : ∀ i j, DifferentiableAt ℂ (fun y => g y i j) x)
    (hinv : ∀ i j, DifferentiableAt ℂ (fun y => (g y)⁻¹ i j) x)
    (hdet : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0) (a i j : Index) :
    coordPartial a (fun y => (g y)⁻¹ i j) x =
      -∑ p : Index, ∑ q : Index, (g x)⁻¹ i p * metricFirst g x a p q * (g x)⁻¹ q j := by
  have hdet0 : (g x).det ≠ 0 := hdet.self_of_nhds
  have hrow : ∀ p : Index,
      ∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
        g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x) = 0 := by
    intro p
    have hev : (fun y => ∑ q : Index, g y p q * (g y)⁻¹ q j) =ᶠ[𝓝 x]
        fun _ => (1 : Matrix Index Index ℂ) p j :=
      hdet.mono fun y hy => congrArg (fun M : Matrix Index Index ℂ => M p j)
        (Matrix.mul_nonsing_inv (g y) (isUnit_iff_ne_zero.2 hy))
    have hconst : coordPartial a (fun _ : MPt => (1 : Matrix Index Index ℂ) p j) x = 0 := by
      rw [coordPartial_eq_fderiv _ x (differentiableAt_const _) a, (hasFDerivAt_const (𝕜 := ℂ) _ x).fderiv]; rfl
    have h0 : coordPartial a (fun y => ∑ q : Index, g y p q * (g y)⁻¹ q j) x = 0 :=
      (coordPartial_congr hev a).trans hconst
    rw [coordPartial_finset_sum Finset.univ _ x (fun q _ => (hg p q).fun_mul (hinv q j)) a] at h0
    refine (Finset.sum_congr rfl fun q _ => ?_).symm.trans h0
    exact coordPartial_mul (fun y => g y p q) (fun y => (g y)⁻¹ q j) x (hg p q) (hinv q j) a
  have hsum : ∑ p : Index, (g x)⁻¹ i p *
      (∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
        g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x)) = 0 := by
    simp_rw [hrow, mul_zero, Finset.sum_const_zero]
  have hsplit : ∑ p : Index, (g x)⁻¹ i p *
      (∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
        g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x)) =
      (∑ p : Index, ∑ q : Index, (g x)⁻¹ i p * metricFirst g x a p q * (g x)⁻¹ q j) +
      coordPartial a (fun y => (g y)⁻¹ i j) x := by
    have h1 : ∀ p : Index, (g x)⁻¹ i p *
        (∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
          g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x)) =
        (∑ q : Index, (g x)⁻¹ i p * metricFirst g x a p q * (g x)⁻¹ q j) +
        (∑ q : Index, ((g x)⁻¹ i p * g x p q) * coordPartial a (fun y => (g y)⁻¹ q j) x) := by
      intro p; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    have him : ∀ q : Index, (∑ p : Index, (g x)⁻¹ i p * g x p q) = (1 : Matrix Index Index ℂ) i q :=
      fun q => congrArg (fun M : Matrix Index Index ℂ => M i q)
        (Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.2 hdet0))
    simp_rw [← Finset.sum_mul, him, Matrix.one_apply]
    simp
  rw [hsplit] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private theorem rgt_inv_symm {M : Matrix Index Index ℂ} (hsym : ∀ a b, M a b = M b a) (a b : Index) :
    M⁻¹ a b = M⁻¹ b a := by
  have hT : M.transpose = M := Matrix.ext fun i j => hsym j i
  have hinvT : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hT]
  exact congrArg (fun N : Matrix Index Index ℂ => N b a) hinvT

private theorem rgt_inv_smul {c : ℂ} (hc : c ≠ 0) {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ :=
  Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)])

/-- Matrix representation of `u ↦ trConn lam g x v u`: entry `(l, k)` is `trConn lam g x v (e_k) l`. -/
private def trConnMat (lam : ℂ) (g : MetricField) (x v : Point) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun l k => trConn lam g x v (Pi.single k 1) l

private theorem trConnMat_mulVec [RayTransHyp T_4_2_tractor_linear] (lam : ℂ) (g : MetricField) (x v : Point) (u : Fin 6 → ℂ) :
    (trConnMat lam g x v).mulVec u = trConn lam g x v u := by
  funext l
  rw [C_4_2_tractor_linear.2.2.2.2.1 lam g x v u l]
  rfl

private theorem rgt_open_star_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set (E × ℂ)} (hW : IsOpen W) {ρ : ℝ} :
    IsOpen {p : E × ℂ | p.2 ∈ ball (0 : ℂ) ρ ∧ ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ W} := by
  let Ω := {p : E × ℂ | p.2 ∈ ball (0 : ℂ) ρ ∧ ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ W}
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

/-! ### Section 2: Auxiliary ray nullity and geodesic equation modulo `ε^(N+2)` -/

/-- Along every source ray `x_z(ε, t) = R.lift.rayPoint ε i z t` of a canonical readout `R`,
the ray velocity is null and satisfies the Levi-Civita geodesic equation of `R.lift.auxMetric ε`
modulo `ε^(N+2)`. -/
private theorem strict_ray_null_and_geodesic [RayTransHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    let x := fun ε s => R.lift.rayPoint ε i z s
    let A := R.lift.auxMetric
    jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 ∧
    ∀ m : Index, jetTrunc (N + 1) (fun ε =>
      deriv (fun s => deriv (x ε) s m) t +
        christoffelAction (A ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) = 0 := by
  intro x A
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hfit := hGraph.2.2.2.2.2.2.2.2.2
  have hrdir : 1 < r_dir := hGraph.2.2.2.1
  have hz_ov : z ∈ C.overlap i i := by rwa [(hGraph.1.2.2.1 i).1]
  have hq_in : ‖(![z 2, z 4] : K5Dir)‖ < r_dir :=
    (pi_norm_lt_iff (zero_lt_one.trans hrdir)).2 fun q => by
      fin_cases q
      · exact (hfit.2.1 i z hz).1
      · exact (hfit.2.1 i z hz).2.1
  let G : ℂ × MPt → ℂ := fun p => R.lift.graph p.1 i p.2 ![z 2, z 4]
  have hGA : ∀ y ∈ ball (0 : MPt) r_pt, AnalyticAt ℂ G (0, y) := fun y hy =>
    AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2)
      (f := fun p : ℂ × MPt => (p.1, p.2, ![z 2, z 4]))
      (hCan.2.2.2.2.2.2.2.2.2.2.1.1 i y (by rw [hCan.1]; exact hy) ![z 2, z 4]
        (by rw [hCan.2.1]; exact hq_in))
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
  have hGpdA : ∀ y ∈ ball (0 : MPt) r_pt, ∀ a : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => coordPartial a (fun u => G (p.1, u)) p.2) (0, y) :=
    fun y hy a => rgt_param_coordPartial_analyticAt (hGA y hy) a
  have hAA : ∀ y ∈ ball (0 : MPt) r_pt, ∀ p q : Index,
      AnalyticAt ℂ (fun u : ℂ × MPt => A u.1 u.2 p q) (0, y) := fun y hy p q =>
    hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 y (by rw [hCan.1]; exact hy) p q
  have hAdet : ∀ y ∈ ball (0 : MPt) r_pt, (A 0 y).det ≠ 0 := fun y hy =>
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 y (by rw [hCan.1]; exact hy)).1
  have hAinvA : ∀ y ∈ ball (0 : MPt) r_pt, ∀ p q : Index,
      AnalyticAt ℂ (fun u : ℂ × MPt => (A u.1 u.2)⁻¹ p q) (0, y) := fun y hy p q =>
    AnalyticMatrixInverse.analyticAt_inverse_component (fun u : ℂ × MPt => A u.1 u.2)
      (hAA y hy) (hAdet y hy) p q
  have hAsym : ∀ ε y a b, A ε y a b = A ε y b a := fun ε y a b => by
    dsimp only [A]; rw [hCan.2.2.2.2.2.1]; exact hJC.2.2.1 _ ε y a b
  have hAinv_sym : ∀ ε y a b, (A ε y)⁻¹ a b = (A ε y)⁻¹ b a :=
    fun ε y a b => rgt_inv_symm (hAsym ε y) a b
  have hxA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, s) :=
    fun s hs a => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) s (by rw [hCan.2.2.1]; exact hs)).1 a
  have hxdA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 a) (0, s) := by
    intro s hs a
    have h1 := hJC.2.1.2.1 (hxA s hs a)
    refine h1.congr ?_
    have hev : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, s), ∀ c : Index, AnalyticAt ℂ (fun u => x v.1 u c) v.2 := by
      rw [Filter.eventually_all]; intro c
      exact (hxA s hs c).eventually_analyticAt.mono fun v hv => rgt_slice_snd hv
    exact hev.mono fun v hv =>
      (congrFun (hJC.2.1.1 fun c => (hv c).differentiableAt.hasDerivAt).deriv a).symm
  have hx0_in : x 0 t ∈ ball (0 : MPt) r_pt := (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz ht).2
  have hx_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => x ε t a) 0 := fun a => rgt_slice_eps (hxA t ht a)
  have hxp_eps : AnalyticAt ℂ (fun ε => x ε t) 0 := AnalyticAt.pi hx_eps
  have hxd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (x ε) t a) 0 := fun a => rgt_slice_eps (hxdA t ht a)
  have hxddA : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (fun s => deriv (x ε) s a) t) 0 :=
    fun a => rgt_slice_eps (hJC.2.1.2.1 (hxdA t ht a))
  have hAx_eps : ∀ p q : Index, AnalyticAt ℂ (fun ε => A ε (x ε t) p q) 0 := fun p q =>
    AnalyticAt.comp (g := fun u : ℂ × MPt => A u.1 u.2 p q) (f := fun ε => (ε, x ε t))
      (hAA (x 0 t) hx0_in p q) (analyticAt_id.prod hxp_eps)
  have hAix_eps : ∀ p q : Index, AnalyticAt ℂ (fun ε => (A ε (x ε t))⁻¹ p q) 0 := fun p q =>
    AnalyticAt.comp (g := fun u : ℂ × MPt => (A u.1 u.2)⁻¹ p q) (f := fun ε => (ε, x ε t))
      (hAinvA (x 0 t) hx0_in p q) (analyticAt_id.prod hxp_eps)
  have hGpdx_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => coordPartial a (fun u => G (ε, u)) (x ε t)) 0 := fun a =>
    AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial a (fun v => G (u.1, v)) u.2)
      (f := fun ε => (ε, x ε t)) (hGpdA (x 0 t) hx0_in a) (analyticAt_id.prod hxp_eps)
  -- Velocity law `∑ b, A ε (x ε s) a b * x' ε s b ≡ ∂_a G(ε, x ε s)` on `ball 0 ρ₀`
  have hvel_s : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Index,
      jetTrunc (N + 1) (fun ε => ∑ b : Index, A ε (x ε s) a b * deriv (x ε) s b) =
        jetTrunc (N + 1) (fun ε => coordPartial a (fun u => G (ε, u)) (x ε s)) := by
    intro s hs a
    have hray := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i i z hz_ov).2.2.2.1 s
      (by rw [hCan.2.2.1]; exact hs) (Pi.single a 1)
    rw [hCan.2.2.2.2.2.2.2.2.1] at hray
    have hlhs : (fun ε => metricPair (A ε (x ε s)) (deriv (x ε) s) (Pi.single a 1)) =
        fun ε => ∑ b : Index, A ε (x ε s) a b * deriv (x ε) s b := funext fun ε => by
      simp only [metricPair, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single a]
      · simp [hAsym ε (x ε s) b a, mul_comm]
      · intro r _ hra; simp [Pi.single_eq_of_ne hra]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    have hxs_in : x 0 s ∈ ball (0 : MPt) r_pt := (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2
    have hxs_eps : AnalyticAt ℂ (fun ε => x ε s) 0 := AnalyticAt.pi fun b => rgt_slice_eps (hxA s hs b)
    have hrhs_ev : (fun ε => fderiv ℂ (fun u => G (ε, u)) (x ε s) (Pi.single a 1)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => coordPartial a (fun u => G (ε, u)) (x ε s) :=
      ((continuousAt_id.prodMk hxs_eps.continuousAt).eventually
        (hGA (x 0 s) hxs_in).eventually_analyticAt).mono fun ε hε =>
          (coordPartial_eq_fderiv _ (x ε s) (rgt_slice_space hε).differentiableAt a).symm
    rw [← hlhs, hray, hJC.1.2.1 (N + 1) hrhs_ev]
  -- Inverted velocity law `x' ε t a ≡ ∑ c, (A ε (x ε t))⁻¹ a c * ∂_c G(ε, x ε t)`
  have hvel_inv : ∀ a : Index,
      jetTrunc (N + 1) (fun ε => deriv (x ε) t a) =
        jetTrunc (N + 1) (fun ε => ∑ c : Index, (A ε (x ε t))⁻¹ a c *
          coordPartial c (fun u => G (ε, u)) (x ε t)) := by
    intro a
    have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε (x ε t)).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun ε => A ε (x ε t)) hAx_eps).continuousAt.eventually_ne
        (hAdet (x 0 t) hx0_in)
    have hcongr : (fun ε => deriv (x ε) t a) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ c : Index, (A ε (x ε t))⁻¹ a c * ∑ b : Index, A ε (x ε t) c b * deriv (x ε) t b :=
      hdet_ev.mono fun ε hε => by
        calc deriv (x ε) t a
            = ∑ b : Index, (1 : Matrix Index Index ℂ) a b * deriv (x ε) t b := by simp [Matrix.one_apply]
          _ = ∑ b : Index, (∑ c : Index, (A ε (x ε t))⁻¹ a c * A ε (x ε t) c b) * deriv (x ε) t b :=
              Finset.sum_congr rfl fun b _ => by
                have hm : (∑ c : Index, (A ε (x ε t))⁻¹ a c * A ε (x ε t) c b) =
                    ((A ε (x ε t))⁻¹ * A ε (x ε t)) a b := rfl
                rw [hm, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hε)]
          _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hJC.1.2.1 (N + 1) hcongr,
      hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun c _ =>
        (hAix_eps a c).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps c b).fun_mul (hxd_eps b))),
      hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun c _ => (hAix_eps a c).fun_mul (hGpdx_eps c))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hAix_eps a c)
          (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps c b).fun_mul (hxd_eps b)),
        hJC.1.2.2.2.2.2.2.1 (N + 1) (hAix_eps a c) (hGpdx_eps c), hvel_s t ht c]
  -- Eikonal function `Eik(ε, y) = ∑ a, ∑ b, (A ε y)⁻¹ a b * ∂_a G * ∂_b G ≡ 0` near `x 0 t`
  let Eik : ℂ × MPt → ℂ := fun p =>
    ∑ a : Index, ∑ b : Index, (A p.1 p.2)⁻¹ a b *
      coordPartial a (fun u => G (p.1, u)) p.2 * coordPartial b (fun u => G (p.1, u)) p.2
  have hEikA : AnalyticAt ℂ Eik (0, x 0 t) :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((hAinvA (x 0 t) hx0_in a b).fun_mul (hGpdA (x 0 t) hx0_in a)).fun_mul (hGpdA (x 0 t) hx0_in b)
  have hEik0 : ∀ᶠ y in 𝓝 (x 0 t), jetTrunc (N + 1) (fun ε => Eik (ε, y)) = 0 := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hx0_in) fun y hy => ?_
    have he := hGraph.2.2.2.2.2.2.2.2.1 i y hy ![z 2, z 4] (mem_ball_zero_iff.2 hq_in)
    have hGeps : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun u => G (ε, u)) y :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => y) 0)).eventually
        (hGA y hy).eventually_analyticAt).mono fun ε hε => (rgt_slice_space hε).differentiableAt
    have hcongr : (fun ε => Eik (ε, y)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ft14LightStageEik (fun p : MPt × K5Dir => ft4GraphLift C.graph ε i p.1 p.2)
          (trialMetricOfGraph (fun e => ft4GraphLift C.graph e (false, false)) ε y)⁻¹ y ![z 2, z 4] :=
      hGeps.mono fun ε hε => by
        dsimp only [Eik, A, ft14LightStageEik]
        rw [hCan.2.2.2.2.2.1]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [coordPartial_eq_fderiv _ y hε a, coordPartial_eq_fderiv _ y hε b]
        dsimp only [G]; rw [hCan.2.2.2.1]; ring
    exact (hJC.1.2.1 (N + 1) hcongr).trans he
  -- Part 1: Null velocity
  have hNull : jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 := by
    have hEik_x : jetTrunc (N + 1) (fun ε => Eik (ε, x ε t)) = 0 :=
      hJC.2.1.2.2.2.2.2.2.2.1 (N + 1) Eik (fun ε => x ε t) hEikA hx_eps hEik0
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
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
        rw [eEik, hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun a _ =>
          (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (hAix_eps a b).fun_mul (hGpdx_eps b)).fun_mul (hGpdx_eps a)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hJC.1.2.2.2.2.2.2.1 (N + 1)
          (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAix_eps a b).fun_mul (hGpdx_eps b))
          (hGpdx_eps a), ← hvel_inv a]
      have h2 : jetTrunc (N + 1) (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =
          ∑ a : Index, jetTrunc (N + 1) (fun ε => deriv (x ε) t a) *
            jetTrunc (N + 1) (fun ε => ∑ b : Index, A ε (x ε t) a b * deriv (x ε) t b) := by
        have eM : (fun ε => metricPair (A ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) =
            fun ε => ∑ a : Index, deriv (x ε) t a * ∑ b : Index, A ε (x ε t) a b * deriv (x ε) t b :=
          funext fun ε => by simp [metricPair, dotProduct, Matrix.mulVec]
        rw [eM, hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun a _ =>
          (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps a b).fun_mul (hxd_eps b))]
        exact Finset.sum_congr rfl fun a _ =>
          hJC.1.2.2.2.2.2.2.1 (N + 1) (hxd_eps a)
            (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps a b).fun_mul (hxd_eps b))
      rw [h1, h2]
      refine Finset.sum_congr rfl fun a _ => by rw [hvel_s t ht a]
    exact hEik_eq.symm.trans hEik_x
  refine ⟨hNull, ?_⟩
  -- Part 2: Differentiate `Eik` in `y^c` and differentiate the velocity law in `t`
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
      exact AnalyticAt.comp (g := ev) (f := fderiv ℂ Eik) (ev.analyticAt _) hEikA.fderiv
    have hEc0 : ∀ᶠ y in 𝓝 (x 0 t), jetTrunc (N + 1) (fun ε => Ec (ε, y)) = 0 :=
      hJC.2.1.2.2.2.2.2.2.1 (N + 1) Eik (x 0 t) hEikA hEik0 (Pi.single c 1)
    have hEc_x : jetTrunc (N + 1) (fun ε => Ec (ε, x ε t)) = 0 :=
      hJC.2.1.2.2.2.2.2.2.2.1 (N + 1) Ec (fun ε => x ε t) hEcA hx_eps hEc0
    have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ u in 𝓝 (x ε t), (A ε u).det ≠ 0 := by
      have hdj : ∀ᶠ p : ℂ × MPt in 𝓝 ((0 : ℂ), x 0 t), (A p.1 p.2).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => A p.1 p.2)
          (hAA (x 0 t) hx0_in)).continuousAt.eventually_ne (hAdet (x 0 t) hx0_in)
      exact ((continuousAt_id.prodMk hxp_eps.continuousAt).eventually
        (eventually_eventually_nhds.2 hdj)).mono fun ε hε =>
          (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun u : MPt => (ε, u)) (x ε t)).eventually hε
    have hreg_ev : ∀ᶠ ε in 𝓝 (0 : ℂ),
        AnalyticAt ℂ Eik (ε, x ε t) ∧ AnalyticAt ℂ (fun u => G (ε, u)) (x ε t) ∧
        (∀ p q, AnalyticAt ℂ (fun u => A ε u p q) (x ε t)) ∧
        (∀ p q, AnalyticAt ℂ (fun u => (A ε u)⁻¹ p q) (x ε t)) := by
      have h1 := (continuousAt_id.prodMk hxp_eps.continuousAt).eventually hEikA.eventually_analyticAt
      have h2 := (continuousAt_id.prodMk hxp_eps.continuousAt).eventually (hGA (x 0 t) hx0_in).eventually_analyticAt
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q, AnalyticAt ℂ (fun u : ℂ × MPt => A u.1 u.2 p q) (ε, x ε t) := by
        rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually (hAA (x 0 t) hx0_in p q).eventually_analyticAt
      have h4 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q, AnalyticAt ℂ (fun u : ℂ × MPt => (A u.1 u.2)⁻¹ p q) (ε, x ε t) := by
        rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually (hAinvA (x 0 t) hx0_in p q).eventually_analyticAt
      filter_upwards [h1, h2, h3, h4] with ε h1ε h2ε h3ε h4ε
      exact ⟨h1ε, rgt_slice_space h2ε, fun p q => rgt_slice_space (h3ε p q),
        fun p q => rgt_slice_space (h4ε p q)⟩
    let W := fun ε a => ∑ b : Index, (A ε (x ε t))⁻¹ a b * coordPartial b (fun u => G (ε, u)) (x ε t)
    have hEc_ev : (fun ε => Ec (ε, x ε t)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => -(∑ p : Index, ∑ q : Index, metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) +
          2 * ∑ a : Index, W ε a * coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
      filter_upwards [hdet_ev, hreg_ev] with ε hdetε ⟨hEε, hGε, hAε, hAiε⟩
      have hcomp : HasFDerivAt (fun u => Eik (ε, u))
          ((fderiv ℂ Eik (ε, x ε t)).comp ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ MPt))) (x ε t) :=
        hEε.differentiableAt.hasFDerivAt.comp (x ε t)
          ((hasFDerivAt_const (𝕜 := ℂ) ε (x ε t)).prodMk (hasFDerivAt_id (x ε t)))
      have hEc_eq : Ec (ε, x ε t) = coordPartial c (fun u => Eik (ε, u)) (x ε t) := by
        rw [coordPartial_eq_fderiv _ (x ε t) hcomp.differentiableAt c, hcomp.fderiv]; rfl
      rw [hEc_eq]
      have hGpdε := fun a => analytic_coordPartial_at (fun u => G (ε, u)) (x ε t) hGε a
      have hterm_d : ∀ a b, DifferentiableAt ℂ
          (fun u => (A ε u)⁻¹ a b * coordPartial a (fun v => G (ε, v)) u * coordPartial b (fun v => G (ε, v)) u) (x ε t) :=
        fun a b => ((hAiε a b).differentiableAt.fun_mul (hGpdε a).differentiableAt).fun_mul (hGpdε b).differentiableAt
      dsimp only [Eik]
      rw [coordPartial_finset_sum Finset.univ _ (x ε t)
        (fun a _ => DifferentiableAt.fun_sum fun b _ => hterm_d a b) c]
      have hinner : ∀ a : Index,
          coordPartial c (fun u => ∑ b : Index, (A ε u)⁻¹ a b *
            coordPartial a (fun v => G (ε, v)) u * coordPartial b (fun v => G (ε, v)) u) (x ε t) =
          ∑ b : Index,
            (coordPartial c (fun u => (A ε u)⁻¹ a b) (x ε t) *
              coordPartial a (fun v => G (ε, v)) (x ε t) * coordPartial b (fun v => G (ε, v)) (x ε t) +
            (A ε (x ε t))⁻¹ a b * coordPartial c (coordPartial a (fun v => G (ε, v))) (x ε t) *
              coordPartial b (fun v => G (ε, v)) (x ε t) +
            (A ε (x ε t))⁻¹ a b * coordPartial a (fun v => G (ε, v)) (x ε t) *
              coordPartial c (coordPartial b (fun v => G (ε, v))) (x ε t)) := fun a => by
        rw [coordPartial_finset_sum Finset.univ _ (x ε t) (fun b _ => hterm_d a b) c]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [coordPartial_mul _ _ (x ε t) ((hAiε a b).differentiableAt.fun_mul (hGpdε a).differentiableAt)
              (hGpdε b).differentiableAt c,
          coordPartial_mul _ _ (x ε t) (hAiε a b).differentiableAt (hGpdε a).differentiableAt c]
        ring
      simp_rw [hinner, Finset.sum_add_distrib]
      have ht1 : (∑ a : Index, ∑ b : Index, coordPartial c (fun u => (A ε u)⁻¹ a b) (x ε t) *
            coordPartial a (fun v => G (ε, v)) (x ε t) * coordPartial b (fun v => G (ε, v)) (x ε t)) =
          -(∑ p : Index, ∑ q : Index, metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) := by
        have hmi := fun a b => rgt_coordPartial_matInv (A ε) (x ε t)
          (fun r s => (hAε r s).differentiableAt) (fun r s => (hAiε r s).differentiableAt) hdetε c a b
        simp_rw [hmi, neg_mul, Finset.sum_neg_distrib]
        congr 1; dsimp only [W]
        calc ∑ a : Index, ∑ b : Index,
              (∑ p : Index, ∑ q : Index, (A ε (x ε t))⁻¹ a p * metricFirst (A ε) (x ε t) c p q * (A ε (x ε t))⁻¹ q b) *
                coordPartial a (fun v => G (ε, v)) (x ε t) * coordPartial b (fun v => G (ε, v)) (x ε t)
            = ∑ a : Index, ∑ b : Index, ∑ p : Index, ∑ q : Index,
                metricFirst (A ε) (x ε t) c p q *
                ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                ((A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
                rw [hAinv_sym ε (x ε t) a p]; ring
          _ = ∑ a : Index, ∑ p : Index, ∑ b : Index, ∑ q : Index,
                metricFirst (A ε) (x ε t) c p q *
                ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                ((A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ p : Index, ∑ a : Index, ∑ b : Index, ∑ q : Index,
                metricFirst (A ε) (x ε t) c p q *
                ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                ((A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) := Finset.sum_comm
          _ = ∑ p : Index, ∑ a : Index, ∑ q : Index, ∑ b : Index,
                metricFirst (A ε) (x ε t) c p q *
                ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                ((A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ p : Index, ∑ q : Index, ∑ a : Index, ∑ b : Index,
                metricFirst (A ε) (x ε t) c p q *
                ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                ((A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ p : Index, ∑ q : Index,
                metricFirst (A ε) (x ε t) c p q *
                (∑ a : Index, (A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                (∑ b : Index, (A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              calc ∑ a : Index, ∑ b : Index,
                      metricFirst (A ε) (x ε t) c p q *
                      ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t)) *
                      ((A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t))
                  = ∑ a : Index,
                      (metricFirst (A ε) (x ε t) c p q * ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t))) *
                      (∑ b : Index, (A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) :=
                    Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
                _ = (∑ a : Index, metricFirst (A ε) (x ε t) c p q *
                      ((A ε (x ε t))⁻¹ p a * coordPartial a (fun v => G (ε, v)) (x ε t))) *
                      (∑ b : Index, (A ε (x ε t))⁻¹ q b * coordPartial b (fun v => G (ε, v)) (x ε t)) :=
                    (Finset.sum_mul _ _ _).symm
                _ = _ := by rw [← Finset.mul_sum]
      have ht2 : (∑ a : Index, ∑ b : Index, (A ε (x ε t))⁻¹ a b *
            coordPartial c (coordPartial a (fun v => G (ε, v))) (x ε t) * coordPartial b (fun v => G (ε, v)) (x ε t)) =
          ∑ a : Index, W ε a * coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) :=
        Finset.sum_congr rfl fun a _ => by
          dsimp only [W]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [coordPartial_commute _ (x ε t) hGε c a]; ring
      have ht3 : (∑ a : Index, ∑ b : Index, (A ε (x ε t))⁻¹ a b *
            coordPartial a (fun v => G (ε, v)) (x ε t) * coordPartial c (coordPartial b (fun v => G (ε, v))) (x ε t)) =
          ∑ b : Index, W ε b * coordPartial b (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by
          dsimp only [W]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by
            rw [hAinv_sym ε (x ε t) a b, coordPartial_commute _ (x ε t) hGε c b]
      rw [ht1, ht2, ht3]; ring
    have hWA : ∀ a : Index, AnalyticAt ℂ (fun ε => W ε a) 0 := fun a =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAix_eps a b).fun_mul (hGpdx_eps b)
    have hmfA : ∀ p q : Index, AnalyticAt ℂ (fun ε => metricFirst (A ε) (x ε t) c p q) 0 := fun p q =>
      AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial c (fun v => A u.1 v p q) u.2)
        (f := fun ε => (ε, x ε t)) (rgt_param_coordPartial_analyticAt (hAA (x 0 t) hx0_in p q) c)
        (analyticAt_id.prod hxp_eps)
    have hG2A : ∀ a : Index, AnalyticAt ℂ
        (fun ε => coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) 0 := fun a =>
      AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial a (fun v => coordPartial c (fun w => G (u.1, w)) v) u.2)
        (f := fun ε => (ε, x ε t)) (rgt_param_coordPartial_analyticAt (hGpdA (x 0 t) hx0_in c) a)
        (analyticAt_id.prod hxp_eps)
    rw [hJC.1.2.1 (N + 1) hEc_ev] at hEc_x
    have hS1A := Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hmfA p q).fun_mul (hWA p)).fun_mul (hWA q)
    have hS2A := Finset.analyticAt_fun_sum Finset.univ fun a _ => (hWA a).fun_mul (hG2A a)
    rw [hJC.1.2.2.2.2.2.1 (N + 1) hS1A.fun_neg (analyticAt_const.fun_mul hS2A),
      hJC.1.2.2.2.2.2.2.2.1 (N + 1) hS1A,
      hJC.1.2.2.2.2.2.2.1 (N + 1) analyticAt_const hS2A, hJC.1.2.2.1 (N + 1)] at hEc_x
    have hS1_eq : jetTrunc (N + 1) (fun ε => ∑ p : Index, ∑ q : Index, metricFirst (A ε) (x ε t) c p q * W ε p * W ε q) =
        jetTrunc (N + 1) (fun ε => ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) := by
      rw [hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun p _ =>
            Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hmfA p q).fun_mul (hWA p)).fun_mul (hWA q),
          hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun p _ =>
            Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hmfA p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun q _ => ((hmfA p q).fun_mul (hWA p)).fun_mul (hWA q),
          hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun q _ => ((hmfA p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hJC.1.2.2.2.2.2.2.1 (N + 1) ((hmfA p q).fun_mul (hWA p)) (hWA q),
          hJC.1.2.2.2.2.2.2.1 (N + 1) (hmfA p q) (hWA p),
          hJC.1.2.2.2.2.2.2.1 (N + 1) ((hmfA p q).fun_mul (hxd_eps p)) (hxd_eps q),
          hJC.1.2.2.2.2.2.2.1 (N + 1) (hmfA p q) (hxd_eps p), ← hvel_inv p, ← hvel_inv q]
    have hS2_eq : jetTrunc (N + 1) (fun ε => ∑ a : Index, W ε a *
          coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) =
        jetTrunc (N + 1) (fun ε => ∑ a : Index, deriv (x ε) t a *
          coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) := by
      rw [hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun a _ => (hWA a).fun_mul (hG2A a),
          hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ fun a _ => (hxd_eps a).fun_mul (hG2A a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hWA a) (hG2A a),
          hJC.1.2.2.2.2.2.2.1 (N + 1) (hxd_eps a) (hG2A a), ← hvel_inv a]
    rw [hS1_eq, hS2_eq] at hEc_x
    have h2eq : algebraMap ℂ (JetAlgebra (N + 1)) 2 *
          jetTrunc (N + 1) (fun ε => ∑ a : Index, deriv (x ε) t a *
            coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t)) =
        jetTrunc (N + 1) (fun ε => ∑ p : Index, ∑ q : Index,
          metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) :=
      eq_of_sub_eq_zero (by linear_combination hEc_x)
    have hhalf := congrArg (fun u => algebraMap ℂ (JetAlgebra (N + 1)) (1 / 2 : ℂ) * u) h2eq
    have h12 : algebraMap ℂ (JetAlgebra (N + 1)) (1 / 2 : ℂ) * algebraMap ℂ (JetAlgebra (N + 1)) 2 = 1 := by
      rw [← map_mul]; norm_num
    rw [← mul_assoc, h12, one_mul] at hhalf
    rw [hhalf, hJC.1.2.2.2.2.2.2.1 (N + 1) analyticAt_const
      (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hmfA p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q)),
      hJC.1.2.2.1 (N + 1)]
  -- Differentiate `∑ b, A c b * x' b ≡ ∂_c G` in `s` at `s = t`
  have hlow_eq : ∀ c : Index,
      jetTrunc (N + 1) (fun ε => ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
        ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
          deriv (x ε) t a * deriv (x ε) t b) = 0 := by
    intro c
    let FL : ℂ × ℂ → ℂ := fun v => ∑ b : Index, A v.1 (x v.1 v.2) c b * deriv (x v.1) v.2 b
    let FR : ℂ × ℂ → ℂ := fun v => coordPartial c (fun u => G (v.1, u)) (x v.1 v.2)
    have hxp2 : AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (0, t) := AnalyticAt.pi fun a => hxA t ht a
    have hFLA : AnalyticAt ℂ FL (0, t) := Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (AnalyticAt.comp (g := fun p : ℂ × MPt => A p.1 p.2 c b) (f := fun v : ℂ × ℂ => (v.1, x v.1 v.2))
        (hAA (x 0 t) hx0_in c b) (analyticAt_fst.prod hxp2)).fun_mul (hxdA t ht b)
    have hFRA : AnalyticAt ℂ FR (0, t) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => coordPartial c (fun u => G (p.1, u)) p.2)
        (f := fun v : ℂ × ℂ => (v.1, x v.1 v.2)) (hGpdA (x 0 t) hx0_in c) (analyticAt_fst.prod hxp2)
    have hder := hJC.2.1.2.2.2.1 (N + 1) hFLA hFRA
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds ht) fun s hs => hvel_s s hs c)
    have hEv_eps : ∀ᶠ ε in 𝓝 (0 : ℂ),
        AnalyticAt ℂ (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) ∧
        (∀ b, AnalyticAt ℂ (fun u => A ε u c b) (x ε t)) ∧
        AnalyticAt ℂ (x ε) t ∧ (∀ b, AnalyticAt ℂ (fun s => deriv (x ε) s b) t) := by
      have h1 := (continuousAt_id.prodMk hxp_eps.continuousAt).eventually (hGpdA (x 0 t) hx0_in c).eventually_analyticAt
      have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 c b) (ε, x ε t) := by
        rw [Filter.eventually_all]; intro b
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually (hAA (x 0 t) hx0_in c b).eventually_analyticAt
      have h3 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
        hxp2.eventually_analyticAt
      have h4 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 b) (ε, t) := by
        rw [Filter.eventually_all]; intro b
        exact (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
          (hxdA t ht b).eventually_analyticAt
      filter_upwards [h1, h2, h3, h4] with ε h1ε h2ε h3ε h4ε
      exact ⟨rgt_slice_space h1ε, fun b => rgt_slice_space (h2ε b), rgt_slice_snd h3ε,
        fun b => rgt_slice_snd (h4ε b)⟩
    have hL_ev : (fun ε => deriv (fun s => FL (ε, s)) t) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b * deriv (x ε) t a * deriv (x ε) t b :=
      hEv_eps.mono fun ε ⟨_, hAε, hxε, hxdε⟩ => by
        dsimp only
        have hd_sum : HasDerivAt (fun s => FL (ε, s))
            (∑ b : Index, ((∑ a : Index, metricFirst (A ε) (x ε t) a c b * deriv (x ε) t a) * deriv (x ε) t b +
              A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t)) t :=
          HasDerivAt.fun_sum fun b _ =>
            (rgt_chain_deriv_ray (hAε b).differentiableAt hxε.differentiableAt).mul
              (hxdε b).differentiableAt.hasDerivAt
        rw [hd_sum.deriv, Finset.sum_add_distrib, add_comm]
        congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have hR_ev : (fun ε => deriv (fun s => FR (ε, s)) t) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ a : Index, deriv (x ε) t a *
          coordPartial a (fun u => coordPartial c (fun v => G (ε, v)) u) (x ε t) :=
      hEv_eps.mono fun ε ⟨hGcε, _, hxε, _⟩ => by
        dsimp only [FR]
        rw [(rgt_chain_deriv_ray hGcε.differentiableAt hxε.differentiableAt).deriv]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hJC.1.2.1 (N + 1) hL_ev, hJC.1.2.1 (N + 1) hR_ev, hEik_pd c] at hder
    have hmf_all : ∀ p q r' : Index, AnalyticAt ℂ (fun ε => metricFirst (A ε) (x ε t) p q r') 0 := fun p q r' =>
      AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial p (fun v => A u.1 v q r') u.2)
        (f := fun ε => (ε, x ε t)) (rgt_param_coordPartial_analyticAt (hAA (x 0 t) hx0_in q r') p)
        (analyticAt_id.prod hxp_eps)
    have hLA := (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hAx_eps c b).fun_mul (hxddA b)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ => ((hmf_all a c b).fun_mul (hxd_eps a)).fun_mul (hxd_eps b))
    have hRA : AnalyticAt ℂ (fun ε => (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index,
        metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) 0 :=
      analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hmf_all c p q).fun_mul (hxd_eps p)).fun_mul (hxd_eps q))
    have hsub0 : jetTrunc (N + 1) (fun ε =>
        (∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b * deriv (x ε) t a * deriv (x ε) t b) -
        (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index, metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) = 0 := by
      rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hLA hRA, hder, sub_self]
    have hsym_eq : (fun ε =>
        (∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a c b * deriv (x ε) t a * deriv (x ε) t b) -
        (1 / 2 : ℂ) * ∑ p : Index, ∑ q : Index, metricFirst (A ε) (x ε t) c p q * deriv (x ε) t p * deriv (x ε) t q) =
        fun ε => ∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b := funext fun ε => by
      have h1 : ∀ a b : Index, metricFirst (A ε) (x ε t) a c b = metricFirst (A ε) (x ε t) a b c :=
        fun a b => by
          show coordPartial a (fun u => A ε u c b) (x ε t) = coordPartial a (fun u => A ε u b c) (x ε t)
          congr 1; funext u; exact hAsym ε u c b
      have h2 : (∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) b a c * deriv (x ε) t a * deriv (x ε) t b) =
          ∑ a : Index, ∑ b : Index, metricFirst (A ε) (x ε t) a b c * deriv (x ε) t a * deriv (x ε) t b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hsub_s : (1 / 2 : ℂ) * (∑ a : Index, ∑ b : Index,
            metricFirst (A ε) (x ε t) a b c * deriv (x ε) t a * deriv (x ε) t b) +
          (1 / 2 : ℂ) * (∑ a : Index, ∑ b : Index,
            metricFirst (A ε) (x ε t) b a c * deriv (x ε) t a * deriv (x ε) t b) -
          (1 / 2 : ℂ) * (∑ a : Index, ∑ b : Index,
            metricFirst (A ε) (x ε t) c a b * deriv (x ε) t a * deriv (x ε) t b) =
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        unfold lowerConnection; ring
      simp_rw [h1]
      linear_combination -(1 / 2 : ℂ) * h2 + hsub_s
    rwa [hsym_eq] at hsub0
  -- Raise index `c` by `(A ε (x ε t))⁻¹ m c`
  intro m
  have hdet_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), (A ε (x ε t)).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun ε => A ε (x ε t)) hAx_eps).continuousAt.eventually_ne
      (hAdet (x 0 t) hx0_in)
  have hmf_all : ∀ p q r' : Index, AnalyticAt ℂ (fun ε => metricFirst (A ε) (x ε t) p q r') 0 := fun p q r' =>
    AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial p (fun v => A u.1 v q r') u.2)
      (f := fun ε => (ε, x ε t)) (rgt_param_coordPartial_analyticAt (hAA (x 0 t) hx0_in q r') p)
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
        christoffelAction (A ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => ∑ c : Index, (A ε (x ε t))⁻¹ m c *
        (∑ b : Index, A ε (x ε t) c b * deriv (fun s => deriv (x ε) s b) t +
          ∑ a : Index, ∑ b : Index, lowerConnection (metricFirst (A ε) (x ε t)) a b c *
            deriv (x ε) t a * deriv (x ε) t b) := by
    refine hdet_ev.mono fun ε hε => ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · calc deriv (fun s => deriv (x ε) s m) t
          = ∑ b : Index, (1 : Matrix Index Index ℂ) m b * deriv (fun s => deriv (x ε) s b) t := by
              simp [Matrix.one_apply]
        _ = ∑ b : Index, (∑ c : Index, (A ε (x ε t))⁻¹ m c * A ε (x ε t) c b) *
              deriv (fun s => deriv (x ε) s b) t :=
              Finset.sum_congr rfl fun b _ => by
                have hm : (∑ c : Index, (A ε (x ε t))⁻¹ m c * A ε (x ε t) c b) =
                    ((A ε (x ε t))⁻¹ * A ε (x ε t)) m b := rfl
                rw [hm, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hε)]
        _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    · unfold christoffelAction connection
      simp only [Matrix.mulVec, dotProduct, ordinaryMetricInverse]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ a : Index, ∑ b : Index, ∑ c : Index,
              (A ε (x ε t))⁻¹ m c * lowerConnection (metricFirst (A ε) (x ε t)) a b c *
                deriv (x ε) t a * deriv (x ε) t b
          = ∑ a : Index, ∑ c : Index, ∑ b : Index,
              (A ε (x ε t))⁻¹ m c * lowerConnection (metricFirst (A ε) (x ε t)) a b c *
                deriv (x ε) t a * deriv (x ε) t b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c : Index, ∑ a : Index, ∑ b : Index,
              (A ε (x ε t))⁻¹ m c * lowerConnection (metricFirst (A ε) (x ε t)) a b c *
                deriv (x ε) t a * deriv (x ε) t b := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
  rw [hJC.1.2.1 (N + 1) hcongr,
    hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun c _ => (hAix_eps m c).fun_mul (hlowA c))]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (hAix_eps m c) (hlowA c), hlow_eq c, mul_zero]

/-! ### Section 3: Physical-scale velocity parallel ODE modulo `ε^(N+2)` -/

/-- Exact conformal Christoffel contraction for `g_phys = σ⁻² A` along a curve with velocity `v`:
`Γ_{g_phys}(v, σ² v)^m = σ² Γ_A(v, v)^m - 2 σ (∂_v σ) v^m + σ A(v, v) (A⁻¹ dσ)^m`. -/
private theorem rgt_conformal_christoffel_action (A : MetricField) (σ : MPt → ℂ) (x v : MPt)
    (hA : ∀ p q, DifferentiableAt ℂ (fun y => A y p q) x) (hdet : (A x).det ≠ 0)
    (hsym : ∀ p q, A x p q = A x q p)
    (hσ : DifferentiableAt ℂ σ x) (hσ0 : σ x ≠ 0) (m : Index) :
    let g_phys : MetricField := fun y => (σ y ^ 2)⁻¹ • A y
    christoffelAction g_phys x v (σ x ^ 2 • v) m =
      σ x ^ 2 * christoffelAction A x v v m -
      2 * σ x * (∑ a : Index, coordPartial a σ x * v a) * v m +
      σ x * metricPair (A x) v v * (∑ n : Index, (A x)⁻¹ m n * coordPartial n σ x) := by
  intro g_phys
  have hω0 : (σ x ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hσ0)
  have hinv_p : (g_phys x)⁻¹ = (σ x ^ 2) • (A x)⁻¹ := by
    change ((σ x ^ 2)⁻¹ • A x)⁻¹ = _
    rw [rgt_inv_smul hω0 hdet, inv_inv]
  have hpd_inv2 : ∀ a : Index, coordPartial a (fun y => (σ y ^ 2)⁻¹) x =
      -2 * (σ x ^ 2)⁻¹ * (coordPartial a σ x / σ x) := by
    intro a
    have hsq : (fun y => (σ y ^ 2)⁻¹) = fun y => (σ y)⁻¹ * (σ y)⁻¹ := funext fun y => by
      rw [sq, mul_inv]
    have hinv_pd : coordPartial a (fun y => (σ y)⁻¹) x = -(coordPartial a σ x) / (σ x ^ 2) := by
      have hev : (fun y => σ y * (σ y)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℂ) :=
        (hσ.continuousAt.eventually_ne hσ0).mono fun y hy => mul_inv_cancel₀ hy
      have h0 : coordPartial a (fun y => σ y * (σ y)⁻¹) x = 0 := by
        rw [coordPartial_congr hev a, coordPartial_eq_fderiv _ x (differentiableAt_const _) a,
          (hasFDerivAt_const (𝕜 := ℂ) _ x).fderiv]; rfl
      rw [coordPartial_mul σ (fun y => (σ y)⁻¹) x hσ (hσ.inv hσ0) a] at h0
      have h1 : σ x * coordPartial a (fun y => (σ y)⁻¹) x = -(coordPartial a σ x * (σ x)⁻¹) :=
        eq_neg_of_add_eq_zero_right h0
      calc coordPartial a (fun y => (σ y)⁻¹) x
          = (σ x)⁻¹ * (σ x * coordPartial a (fun y => (σ y)⁻¹) x) := by
            rw [← mul_assoc, inv_mul_cancel₀ hσ0, one_mul]
        _ = (σ x)⁻¹ * (-(coordPartial a σ x * (σ x)⁻¹)) := by rw [h1]
        _ = -(coordPartial a σ x) / (σ x ^ 2) := by field_simp [hσ0]
    rw [hsq, coordPartial_mul (fun y => (σ y)⁻¹) (fun y => (σ y)⁻¹) x (hσ.inv hσ0) (hσ.inv hσ0) a, hinv_pd]
    field_simp [hσ0]; ring
  have hmf_p : ∀ a b c : Index, metricFirst g_phys x a b c =
      (σ x ^ 2)⁻¹ * (metricFirst A x a b c - 2 * (coordPartial a σ x / σ x) * A x b c) := by
    intro a b c
    change coordPartial a (fun y => (σ y ^ 2)⁻¹ * A y b c) x = _
    rw [coordPartial_mul (fun y => (σ y ^ 2)⁻¹) (fun y => A y b c) x
      ((hσ.pow 2).inv (pow_ne_zero 2 hσ0)) (hA b c) a, hpd_inv2 a]
    change _ + _ * metricFirst A x a b c = _
    ring
  have hconn_p : ∀ a b : Index, connection g_phys (ordinaryMetricInverse g_phys) x a b m =
      connection A (ordinaryMetricInverse A) x a b m -
      (1 : Matrix Index Index ℂ) m a * (coordPartial b σ x / σ x) -
      (1 : Matrix Index Index ℂ) m b * (coordPartial a σ x / σ x) +
      A x a b * (∑ n : Index, (A x)⁻¹ m n * (coordPartial n σ x / σ x)) := by
    intro a b
    simp only [connection, Matrix.mulVec, dotProduct, ordinaryMetricInverse, lowerConnection,
      hinv_p, Matrix.smul_apply, smul_eq_mul, hmf_p]
    have h1 : σ x ^ 2 * (σ x ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hσ0)
    have hterm : ∀ n : Index, (σ x ^ 2 * (A x)⁻¹ m n) *
          (((σ x ^ 2)⁻¹ * (metricFirst A x a b n - 2 * (coordPartial a σ x / σ x) * A x b n) +
            (σ x ^ 2)⁻¹ * (metricFirst A x b a n - 2 * (coordPartial b σ x / σ x) * A x a n) -
            (σ x ^ 2)⁻¹ * (metricFirst A x n a b - 2 * (coordPartial n σ x / σ x) * A x a b)) / 2) =
        (A x)⁻¹ m n * ((metricFirst A x a b n + metricFirst A x b a n - metricFirst A x n a b) / 2) -
        ((A x)⁻¹ m n * A x n a) * (coordPartial b σ x / σ x) -
        ((A x)⁻¹ m n * A x n b) * (coordPartial a σ x / σ x) +
        A x a b * ((A x)⁻¹ m n * (coordPartial n σ x / σ x)) := by
      intro n
      rw [hsym b n, hsym a n]
      linear_combination h1 * ((A x)⁻¹ m n *
        ((metricFirst A x a b n + metricFirst A x b a n - metricFirst A x n a b) / 2 -
         (coordPartial a σ x / σ x) * A x n b - (coordPartial b σ x / σ x) * A x n a +
         (coordPartial n σ x / σ x) * A x a b))
    have him : ∀ p : Index, (∑ n : Index, (A x)⁻¹ m n * A x n p) = (1 : Matrix Index Index ℂ) m p :=
      fun p => congrArg (fun M : Matrix Index Index ℂ => M m p)
        (Matrix.nonsing_inv_mul (A x) (isUnit_iff_ne_zero.2 hdet))
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, him]
  unfold christoffelAction
  simp only [Pi.smul_apply, smul_eq_mul, hconn_p]
  have hsplit : ∀ a b : Index,
      (connection A (ordinaryMetricInverse A) x a b m -
        (1 : Matrix Index Index ℂ) m a * (coordPartial b σ x / σ x) -
        (1 : Matrix Index Index ℂ) m b * (coordPartial a σ x / σ x) +
        A x a b * (∑ n : Index, (A x)⁻¹ m n * (coordPartial n σ x / σ x))) *
        v a * (σ x ^ 2 * v b) =
      σ x ^ 2 * (connection A (ordinaryMetricInverse A) x a b m * v a * v b) -
      σ x * ((1 : Matrix Index Index ℂ) m a * v a) * (coordPartial b σ x * v b) -
      σ x * ((1 : Matrix Index Index ℂ) m b * v b) * (coordPartial a σ x * v a) +
      σ x * (v a * (A x a b * v b)) * (∑ n : Index, (A x)⁻¹ m n * coordPartial n σ x) := by
    intro a b
    have hs : (∑ n : Index, (A x)⁻¹ m n * (coordPartial n σ x / σ x)) =
        (σ x)⁻¹ * (∑ n : Index, (A x)⁻¹ m n * coordPartial n σ x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hs]; field_simp [hσ0]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ a : Index, (1 : Matrix Index Index ℂ) m a * v a) = v m := by simp [Matrix.one_apply]
  have hch_t : (∑ a : Index, ∑ b : Index, σ x ^ 2 * (connection A (ordinaryMetricInverse A) x a b m * v a * v b)) =
      σ x ^ 2 * christoffelAction A x v v m := by
    unfold christoffelAction
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  have htr1 : (∑ a : Index, ∑ b : Index, σ x * ((1 : Matrix Index Index ℂ) m a * v a) * (coordPartial b σ x * v b)) =
      σ x * v m * ∑ b : Index, coordPartial b σ x * v b := by
    calc _ = ∑ a : Index, (σ x * ((1 : Matrix Index Index ℂ) m a * v a)) * (∑ b : Index, coordPartial b σ x * v b) :=
          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ a : Index, σ x * ((1 : Matrix Index Index ℂ) m a * v a)) * (∑ b : Index, coordPartial b σ x * v b) :=
          (Finset.sum_mul _ _ _).symm
      _ = σ x * (∑ a : Index, (1 : Matrix Index Index ℂ) m a * v a) * (∑ b : Index, coordPartial b σ x * v b) := by
          rw [← Finset.mul_sum]
      _ = _ := by rw [hs1]
  have htr2 : (∑ a : Index, ∑ b : Index, σ x * ((1 : Matrix Index Index ℂ) m b * v b) * (coordPartial a σ x * v a)) =
      σ x * v m * ∑ a : Index, coordPartial a σ x * v a := by
    rw [Finset.sum_comm]; exact htr1
  have hmp_t : (∑ a : Index, ∑ b : Index,
        σ x * (v a * (A x a b * v b)) * (∑ n : Index, (A x)⁻¹ m n * coordPartial n σ x)) =
      σ x * metricPair (A x) v v * (∑ n : Index, (A x)⁻¹ m n * coordPartial n σ x) := by
    have hmp : (∑ a : Index, ∑ b : Index, v a * (A x a b * v b)) = metricPair (A x) v v := by
      simp [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc ∑ a : Index, ∑ b : Index,
            σ x * (v a * (A x a b * v b)) * (∑ n : Index, (A x)⁻¹ m n * coordPartial n σ x)
        = (∑ a : Index, ∑ b : Index, σ x * (v a * (A x a b * v b))) *
            (∑ n : Index, (A x)⁻¹ m n * coordPartial n σ x) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
      _ = σ x * (∑ a : Index, ∑ b : Index, v a * (A x a b * v b)) *
            (∑ n : Index, (A x)⁻¹ m n * coordPartial n σ x) := by
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [hmp]
  unfold christoffelAction at hch_t
  rw [hch_t, htr1, htr2, hmp_t]; ring

/-- Along any source ray `x_z(ε, t)`, the physical-scale tangent vector
`k_phys(ε, t) := d(ε, x_z(ε, t))^2 • x_z'(ε, t)` is null and parallel-transported by
`trConn (ε * Λ) (R.lift.rawMetric ε)` modulo `ε^(N+2)`. -/
private theorem strict_phys_velocity_parallel_ode [RayTransHyp T_4_2_tractor_const_data] [RayTransHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) :
    let x := fun ε s => R.lift.rayPoint ε i z s
    let k_phys : ℂ → ℂ → MPt := fun ε s => R.lift.density ε (x ε s) ^ 2 • deriv (x ε) s
    ∀ q : Fin 6, jetTrunc (N + 1) (fun ε =>
      deriv (fun s => trTheta (k_phys ε s) q) t +
        trConn (ε * Λ) (R.lift.rawMetric ε) (x ε t) (deriv (x ε) t) (trTheta (k_phys ε t)) q) = 0 := by
  intro x k_phys q
  have hJC := C_5_ft14_step_jet_calculus_v1
  have ⟨hNull, hGeo⟩ := strict_ray_null_and_geodesic C d B R hGraph hCan hz ht
  have hx0_in : x 0 t ∈ ball (0 : MPt) r_pt := (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz ht).2
  have hxA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t) := fun a =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t (by rw [hCan.2.2.1]; exact ht)).1 a
  have hxp2 : AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2) (0, t) := AnalyticAt.pi hxA
  have hxdA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (x v.1) v.2 a) (0, t) := fun a => by
    have h1 := hJC.2.1.2.1 (hxA a)
    refine h1.congr ?_
    have hev : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, t), ∀ c : Index, AnalyticAt ℂ (fun u => x v.1 u c) v.2 := by
      rw [Filter.eventually_all]; intro c
      exact (hxA c).eventually_analyticAt.mono fun v hv => rgt_slice_snd hv
    exact hev.mono fun v hv =>
      (congrFun (hJC.2.1.1 fun c => (hv c).differentiableAt.hasDerivAt).deriv a).symm
  have hdA : AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (0, x 0 t) := (hDen _ hx0_in).1
  have hd0 : d 0 (x 0 t) ≠ 0 := (hDen _ hx0_in).2.1
  have hAA : ∀ p q' : Index, AnalyticAt ℂ (fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 p q') (0, x 0 t) :=
    fun p q' => hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.1 (x 0 t) (by rw [hCan.1]; exact hx0_in) p q'
  have hAdet : (R.lift.auxMetric 0 (x 0 t)).det ≠ 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 (x 0 t) (by rw [hCan.1]; exact hx0_in)).1
  have hAsym : ∀ ε y a b, R.lift.auxMetric ε y a b = R.lift.auxMetric ε y b a := fun ε y a b => by
    rw [hCan.2.2.2.2.2.1]; exact hJC.2.2.1 _ ε y a b
  have hraw_eq : ∀ ε y, R.lift.rawMetric ε y = (d ε y ^ 2)⁻¹ • R.lift.auxMetric ε y := fun ε y => by
    rw [hCan.2.2.2.2.2.2.1, hCan.2.2.2.2.2.1]; rfl
  have hxp_eps : AnalyticAt ℂ (fun ε => x ε t) 0 := AnalyticAt.pi fun a => rgt_slice_eps (hxA a)
  have hxd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (x ε) t a) 0 := fun a => rgt_slice_eps (hxdA a)
  have hxdd_eps : ∀ a : Index, AnalyticAt ℂ (fun ε => deriv (fun s => deriv (x ε) s a) t) 0 :=
    fun a => rgt_slice_eps (hJC.2.1.2.1 (hxdA a))
  have hd_x : AnalyticAt ℂ (fun ε => d ε (x ε t)) 0 :=
    AnalyticAt.comp (g := fun p : ℂ × MPt => d p.1 p.2) (f := fun ε => (ε, x ε t))
      hdA (analyticAt_id.prod hxp_eps)
  -- Null pairing in physical metric: `g_phys(x', k_phys) = g_aux(x', x') ≡ 0`
  have hpair_eq : (fun ε => metricPair (R.lift.rawMetric ε (x ε t)) (deriv (x ε) t) (k_phys ε t)) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => metricPair (R.lift.auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t) :=
    (hd_x.continuousAt.eventually_ne hd0).mono fun ε hε => by
      dsimp only [k_phys]
      rw [hCan.2.2.2.2.1, hraw_eq]
      simp only [metricPair, Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : (d ε (x ε t) ^ 2)⁻¹ * d ε (x ε t) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hε)
      linear_combination h1 * (R.lift.auxMetric ε (x ε t) a b * deriv (x ε) t b)
  -- Check each of the 6 tractor slots!
  have htrTheta_0 : ∀ v, trTheta v 0 = 0 := fun v => (C_4_2_tractor_const_data.1 0 0 v).1
  have htrTheta_5 : ∀ v, trTheta v 5 = 0 := fun v => (C_4_2_tractor_const_data.1 0 0 v).2.1
  have htrTheta_mu : ∀ v, trMu (trTheta v) = v := fun v => (C_4_2_tractor_const_data.1 0 0 v).2.2
  -- Slot 0 and Slot 5
  have hslot0 : jetTrunc (N + 1) (fun ε => deriv (fun s => trTheta (k_phys ε s) 0) t +
      trConn (ε * Λ) (R.lift.rawMetric ε) (x ε t) (deriv (x ε) t) (trTheta (k_phys ε t)) 0) = 0 := by
    have hev : (fun ε => deriv (fun s => trTheta (k_phys ε s) 0) t +
          trConn (ε * Λ) (R.lift.rawMetric ε) (x ε t) (deriv (x ε) t) (trTheta (k_phys ε t)) 0) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => -(metricPair (R.lift.auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) :=
      hpair_eq.mono fun ε hε => by
        dsimp only at hε ⊢
        simp_rw [htrTheta_0, deriv_const, zero_add]
        unfold trConn
        rw [(C_4_2_tractor_const_data.1 _ _ _).1, htrTheta_mu, hε]
    have hmpA : AnalyticAt ℂ (fun ε => metricPair (R.lift.auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 a b)
            (f := fun ε => (ε, x ε t)) (hAA a b) (analyticAt_id.prod hxp_eps)).fun_mul (hxd_eps b))
    rw [hJC.1.2.1 (N + 1) hev, hJC.1.2.2.2.2.2.2.2.1 (N + 1) hmpA, hNull, neg_zero]
  have hslot5 : jetTrunc (N + 1) (fun ε => deriv (fun s => trTheta (k_phys ε s) 5) t +
      trConn (ε * Λ) (R.lift.rawMetric ε) (x ε t) (deriv (x ε) t) (trTheta (k_phys ε t)) 5) = 0 := by
    have hev : (fun ε => deriv (fun s => trTheta (k_phys ε s) 5) t +
          trConn (ε * Λ) (R.lift.rawMetric ε) (x ε t) (deriv (x ε) t) (trTheta (k_phys ε t)) 5) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => -((ε * Λ) / 6) * metricPair (R.lift.auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t) :=
      hpair_eq.mono fun ε hε => by
        dsimp only at hε ⊢
        simp_rw [htrTheta_5, deriv_const, zero_add]
        unfold trConn
        rw [(C_4_2_tractor_const_data.1 _ _ _).2.1, htrTheta_mu, hε]
    have hmpA : AnalyticAt ℂ (fun ε => metricPair (R.lift.auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 a b)
            (f := fun ε => (ε, x ε t)) (hAA a b) (analyticAt_id.prod hxp_eps)).fun_mul (hxd_eps b))
    have hcoeffA : AnalyticAt ℂ (fun ε : ℂ => -((ε * Λ) / 6)) 0 :=
      ((analyticAt_id.fun_mul analyticAt_const).div_const).fun_neg
    rw [hJC.1.2.1 (N + 1) hev,
      hJC.1.2.2.2.2.2.2.1 (N + 1) hcoeffA hmpA,
      hNull, mul_zero]
  -- Slots 1..4: `k_phys' + Γ_{g_phys}(x', k_phys) = d²(x'' + Γ_A(x', x')) + d A(x', x') (A⁻¹ dd) ≡ 0`
  have hslotMu : ∀ m : Index,
      jetTrunc (N + 1) (fun ε => deriv (fun s => trTheta (k_phys ε s) (trIdx m)) t +
        trConn (ε * Λ) (R.lift.rawMetric ε) (x ε t) (deriv (x ε) t) (trTheta (k_phys ε t)) (trIdx m)) = 0 := by
    intro m
    have hreg : ∀ᶠ ε in 𝓝 (0 : ℂ),
        (∀ p q', AnalyticAt ℂ (fun y => R.lift.auxMetric ε y p q') (x ε t)) ∧
        (R.lift.auxMetric ε (x ε t)).det ≠ 0 ∧
        AnalyticAt ℂ (d ε) (x ε t) ∧ d ε (x ε t) ≠ 0 ∧
        AnalyticAt ℂ (x ε) t ∧ AnalyticAt ℂ (fun s => deriv (x ε) s m) t := by
      have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q', AnalyticAt ℂ (fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 p q') (ε, x ε t) := by
        rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q'
        exact (continuousAt_id.prodMk hxp_eps.continuousAt).eventually (hAA p q').eventually_analyticAt
      have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), (R.lift.auxMetric ε (x ε t)).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det (fun ε => R.lift.auxMetric ε (x ε t))
          (fun p q' => AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 p q')
            (f := fun ε => (ε, x ε t)) (hAA p q') (analyticAt_id.prod hxp_eps))).continuousAt.eventually_ne hAdet
      have h3 := (continuousAt_id.prodMk hxp_eps.continuousAt).eventually hdA.eventually_analyticAt
      have h4 := hd_x.continuousAt.eventually_ne hd0
      have h5 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
        hxp2.eventually_analyticAt
      have h6 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
        (hxdA m).eventually_analyticAt
      filter_upwards [h1, h2, h3, h4, h5, h6] with ε h1ε h2ε h3ε h4ε h5ε h6ε
      exact ⟨fun p q' => rgt_slice_space (h1ε p q'), h2ε, rgt_slice_space h3ε, h4ε,
        rgt_slice_snd h5ε, rgt_slice_snd h6ε⟩
    have hev : (fun ε => deriv (fun s => trTheta (k_phys ε s) (trIdx m)) t +
          trConn (ε * Λ) (R.lift.rawMetric ε) (x ε t) (deriv (x ε) t) (trTheta (k_phys ε t)) (trIdx m)) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => d ε (x ε t) ^ 2 * (deriv (fun s => deriv (x ε) s m) t +
            christoffelAction (R.lift.auxMetric ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) +
          d ε (x ε t) * metricPair (R.lift.auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t) *
            (∑ n : Index, (R.lift.auxMetric ε (x ε t))⁻¹ m n * coordPartial n (d ε) (x ε t)) := by
      filter_upwards [hreg] with ε ⟨hAε, hdetε, hdε, hd0ε, hxε, hxdε⟩
      have hθm : ∀ v : MPt, trTheta v (trIdx m) = v m := fun v => congrFun (htrTheta_mu v) m
      have htr_m : trConn (ε * Λ) (R.lift.rawMetric ε) (x ε t) (deriv (x ε) t) (trTheta (k_phys ε t)) (trIdx m) =
          christoffelAction (R.lift.rawMetric ε) (x ε t) (deriv (x ε) t) (k_phys ε t) m := by
        unfold trConn
        change trMu (trVec _ _ _) m = _
        rw [(C_4_2_tractor_const_data.1 _ _ _).2.2, htrTheta_0, htrTheta_5, htrTheta_mu]
        simp
      have hd_ray : HasDerivAt (fun s => d ε (x ε s) ^ 2)
          (2 * d ε (x ε t) * ∑ a : Index, coordPartial a (d ε) (x ε t) * deriv (x ε) t a) t := by
        have h1 := (rgt_chain_deriv_ray hdε.differentiableAt hxε.differentiableAt).pow 2
        refine h1.congr_deriv ?_; ring
      have hk_der : HasDerivAt (fun s => d ε (x ε s) ^ 2 * deriv (x ε) s m)
          ((2 * d ε (x ε t) * ∑ a : Index, coordPartial a (d ε) (x ε t) * deriv (x ε) t a) * deriv (x ε) t m +
            d ε (x ε t) ^ 2 * deriv (fun s => deriv (x ε) s m) t) t :=
        hd_ray.mul hxdε.differentiableAt.hasDerivAt
      simp_rw [hθm, htr_m]
      dsimp only [k_phys]
      rw [hCan.2.2.2.2.1, show (fun s => (d ε (x ε s) ^ 2 • deriv (x ε) s) m) =
        fun s => d ε (x ε s) ^ 2 * deriv (x ε) s m from rfl, hk_der.deriv]
      have hcc := rgt_conformal_christoffel_action (R.lift.auxMetric ε) (d ε) (x ε t) (deriv (x ε) t)
        (fun p q' => (hAε p q').differentiableAt) hdetε (hAsym ε (x ε t)) hdε.differentiableAt hd0ε m
      rw [show R.lift.rawMetric ε = fun y => (d ε y ^ 2)⁻¹ • R.lift.auxMetric ε y from funext (hraw_eq ε), hcc]
      ring
    have hA_invA : ∀ n : Index, AnalyticAt ℂ (fun ε => (R.lift.auxMetric ε (x ε t))⁻¹ m n) 0 := fun n =>
      AnalyticAt.comp (g := fun u : ℂ × MPt => (R.lift.auxMetric u.1 u.2)⁻¹ m n) (f := fun ε => (ε, x ε t))
        (AnalyticMatrixInverse.analyticAt_inverse_component (fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2) hAA hAdet m n)
        (analyticAt_id.prod hxp_eps)
    have hchA : AnalyticAt ℂ (fun ε => christoffelAction (R.lift.auxMetric ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) 0 := by
      unfold christoffelAction connection
      simp only [Matrix.mulVec, dotProduct, ordinaryMetricInverse, lowerConnection]
      refine Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          ((Finset.analyticAt_fun_sum Finset.univ fun n _ =>
            (hA_invA n).fun_mul
              ((((AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial a (fun v => R.lift.auxMetric u.1 v b n) u.2)
                  (f := fun ε => (ε, x ε t)) (rgt_param_coordPartial_analyticAt (hAA b n) a) (analyticAt_id.prod hxp_eps)).fun_add
                (AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial b (fun v => R.lift.auxMetric u.1 v a n) u.2)
                  (f := fun ε => (ε, x ε t)) (rgt_param_coordPartial_analyticAt (hAA a n) b) (analyticAt_id.prod hxp_eps))).fun_sub
                (AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial n (fun v => R.lift.auxMetric u.1 v a b) u.2)
                  (f := fun ε => (ε, x ε t)) (rgt_param_coordPartial_analyticAt (hAA a b) n) (analyticAt_id.prod hxp_eps))).div_const)).fun_mul
            (hxd_eps a)).fun_mul (hxd_eps b)
    have hmpA : AnalyticAt ℂ (fun ε => metricPair (R.lift.auxMetric ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun a _ =>
        (hxd_eps a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.auxMetric u.1 u.2 a b)
            (f := fun ε => (ε, x ε t)) (hAA a b) (analyticAt_id.prod hxp_eps)).fun_mul (hxd_eps b))
    have hgrad_d : AnalyticAt ℂ (fun ε => ∑ n : Index, (R.lift.auxMetric ε (x ε t))⁻¹ m n * coordPartial n (d ε) (x ε t)) 0 :=
      Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        (hA_invA n).fun_mul (AnalyticAt.comp (g := fun u : ℂ × MPt => coordPartial n (fun v => d u.1 v) u.2)
          (f := fun ε => (ε, x ε t)) (rgt_param_coordPartial_analyticAt hdA n) (analyticAt_id.prod hxp_eps))
    have hd2_x : AnalyticAt ℂ (fun ε => d ε (x ε t) ^ 2) 0 := hd_x.pow 2
    rw [hJC.1.2.1 (N + 1) hev,
      hJC.1.2.2.2.2.2.1 (N + 1) (hd2_x.fun_mul ((hxdd_eps m).fun_add hchA))
        ((hd_x.fun_mul hmpA).fun_mul hgrad_d),
      hJC.1.2.2.2.2.2.2.1 (N + 1) hd2_x ((hxdd_eps m).fun_add hchA), hGeo m, mul_zero, zero_add,
      hJC.1.2.2.2.2.2.2.1 (N + 1) (hd_x.fun_mul hmpA) hgrad_d,
      hJC.1.2.2.2.2.2.2.1 (N + 1) hd_x hmpA, hNull, mul_zero, zero_mul]
  fin_cases q
  · exact hslot0
  · exact hslotMu (0, 0)
  · exact hslotMu (0, 1)
  · exact hslotMu (1, 0)
  · exact hslotMu (1, 1)
  · exact hslot5

/-! ### Section 4: Per-ray canonical tractor parallel transport, adjoint inverse, and uniqueness -/

/-- Analyticity of the connection matrix `trConnMat (ε * Λ) (R.lift.rawMetric ε) (x ε t) (x' ε t)`
along a source ray. -/
private theorem rgt_trConnMat_analyticAt [RayTransHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) (l k : Fin 6) :
    AnalyticAt ℂ (fun p : ℂ × ℂ =>
      trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
        (deriv (R.lift.rayPoint p.1 i z) p.2) l k) (0, t) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hx0_in : R.lift.rayPoint 0 i z t ∈ ball (0 : MPt) r_pt :=
    (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz ht).2
  have hxA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (0, t) := fun a =>
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) t (by rw [hCan.2.2.1]; exact ht)).1 a
  have hxp2 : AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2) (0, t) := AnalyticAt.pi hxA
  have hxdA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (R.lift.rayPoint v.1 i z) v.2 a) (0, t) := fun a => by
    refine (hJC.2.1.2.1 (hxA a)).congr ?_
    have hev : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, t), ∀ c : Index, AnalyticAt ℂ (fun u => R.lift.rayPoint v.1 i z u c) v.2 := by
      rw [Filter.eventually_all]; intro c
      exact (hxA c).eventually_analyticAt.mono fun v hv => rgt_slice_snd hv
    exact hev.mono fun v hv =>
      (congrFun (hJC.2.1.1 fun c => (hv c).differentiableAt.hasDerivAt).deriv a).symm
  have hgA : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × MPt => R.lift.rawMetric u.1 u.2 a b) (0, R.lift.rayPoint 0 i z t) :=
    fun a b => (hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hx0_in)).2 a b
  have hg_det0 : (R.lift.rawMetric 0 (R.lift.rayPoint 0 i z t)).det ≠ 0 := by
    have hAdet : (R.lift.auxMetric 0 (R.lift.rayPoint 0 i z t)).det ≠ 0 :=
      (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hx0_in)).1
    have hd0 : d 0 (R.lift.rayPoint 0 i z t) ≠ 0 := (hDen _ hx0_in).2.1
    have hraw_eq : R.lift.rawMetric 0 (R.lift.rayPoint 0 i z t) =
        (d 0 (R.lift.rayPoint 0 i z t) ^ 2)⁻¹ • R.lift.auxMetric 0 (R.lift.rayPoint 0 i z t) := by
      rw [hCan.2.2.2.2.2.2.1, hCan.2.2.2.2.2.1]; rfl
    rw [hraw_eq, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hd0))) hAdet
  have hginvA : ∀ a b : Index,
      AnalyticAt ℂ (fun u : ℂ × MPt => (R.lift.rawMetric u.1 u.2)⁻¹ a b) (0, R.lift.rayPoint 0 i z t) :=
    fun a b => AnalyticMatrixInverse.analyticAt_inverse_component
      (fun u : ℂ × MPt => R.lift.rawMetric u.1 u.2) hgA hg_det0 a b
  have hconnA : ∀ a b m : Index, AnalyticAt ℂ (fun p : ℂ × ℂ =>
      connection (R.lift.rawMetric p.1) (ordinaryMetricInverse (R.lift.rawMetric p.1))
        (R.lift.rayPoint p.1 i z p.2) a b m) (0, t) := by
    intro a b m
    have h1 : AnalyticAt ℂ (fun u : ℂ × MPt =>
        connection (R.lift.rawMetric u.1) (ordinaryMetricInverse (R.lift.rawMetric u.1)) u.2 a b m)
        (0, R.lift.rayPoint 0 i z t) := by
      simp only [connection, Matrix.mulVec, dotProduct, ordinaryMetricInverse, lowerConnection, metricFirst]
      exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        (hginvA m n).fun_mul
          ((((rgt_param_coordPartial_analyticAt (hgA b n) a).fun_add
            (rgt_param_coordPartial_analyticAt (hgA a n) b)).fun_sub
            (rgt_param_coordPartial_analyticAt (hgA a b) n)).div_const)
    exact AnalyticAt.comp
      (g := fun u : ℂ × MPt => connection (R.lift.rawMetric u.1) (ordinaryMetricInverse (R.lift.rawMetric u.1)) u.2 a b m)
      (f := fun p : ℂ × ℂ => (p.1, R.lift.rayPoint p.1 i z p.2)) h1 (analyticAt_fst.prod hxp2)
  have hgxA : ∀ a b : Index, AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.rawMetric p.1 (R.lift.rayPoint p.1 i z p.2) a b) (0, t) :=
    fun a b => AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.rawMetric u.1 u.2 a b)
      (f := fun p : ℂ × ℂ => (p.1, R.lift.rayPoint p.1 i z p.2)) (hgA a b) (analyticAt_fst.prod hxp2)
  have hmpA : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      metricPair (R.lift.rawMetric p.1 (R.lift.rayPoint p.1 i z p.2))
        (deriv (R.lift.rayPoint p.1 i z) p.2) (trMu (Pi.single k (1 : ℂ)))) (0, t) := by
    unfold metricPair Matrix.mulVec dotProduct
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (hxdA a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hgxA a b).fun_mul analyticAt_const)
  have hchA : ∀ m : Index, AnalyticAt ℂ (fun p : ℂ × ℂ =>
      christoffelAction (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
        (deriv (R.lift.rayPoint p.1 i z) p.2) (trMu (Pi.single k (1 : ℂ))) m) (0, t) := fun m =>
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        ((hconnA a b m).fun_mul (hxdA a)).fun_mul analyticAt_const
  simp only [trConnMat, Matrix.of_apply, trConn, trVec]
  fin_cases l
  · exact hmpA.fun_neg
  · exact (hchA (0, 0)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add
        analyticAt_const).fun_mul (hxdA (0, 0)))
  · exact (hchA (0, 1)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add
        analyticAt_const).fun_mul (hxdA (0, 1)))
  · exact (hchA (1, 0)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add
        analyticAt_const).fun_mul (hxdA (1, 0)))
  · exact (hchA (1, 1)).fun_add
      (((((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_mul analyticAt_const).fun_add
        analyticAt_const).fun_mul (hxdA (1, 1)))
  · exact (((analyticAt_fst.fun_mul analyticAt_const).div_const).fun_neg).fun_mul hmpA

/-- Constructs the canonical standard tractor parallel transport `U_z` along the source ray `i, z`
together with its exact jointly analytic two-sided inverse `Uinv_z` solving the adjoint ODE. -/
private theorem strict_exists_ray_tractor_transport [RayTransHyp T_4_2_tractor_linear] [RayTransHyp T_holo_linear_ode_star] [RayTransHyp T_holo_osgood] [RayTransHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i) :
    ∃ (U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ),
      IsSourceRayTractorTransport Λ R i z U ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1) ∧
      (∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
        Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
        ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
          ((Uinv p.1 p.2 * trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
            (deriv (R.lift.rayPoint p.1 i z) p.2)) a b) p.2) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  let Amat : ℂ × ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun p =>
    trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
      (deriv (R.lift.rayPoint p.1 i z) p.2)
  let W : Set (ℂ × ℂ) :=
    {p | p.2 ∈ ball (0 : ℂ) ρ₀ ∧ ∀ l k : Fin 6, AnalyticAt ℂ (fun q : ℂ × ℂ => Amat q l k) p}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {p : ℂ × ℂ | p.2 ∈ ball (0 : ℂ) ρ₀} := isOpen_ball.preimage continuous_snd
    have h2 : IsOpen {p : ℂ × ℂ | ∀ l k : Fin 6, AnalyticAt ℂ (fun q : ℂ × ℂ => Amat q l k) p} := by
      have : {p : ℂ × ℂ | ∀ l k : Fin 6, AnalyticAt ℂ (fun q : ℂ × ℂ => Amat q l k) p} =
          ⋂ (l : Fin 6) (k : Fin 6), {p : ℂ × ℂ | AnalyticAt ℂ (fun q : ℂ × ℂ => Amat q l k) p} := by
        ext p; simp
      rw [this]
      exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun k =>
        isOpen_iff_mem_nhds.2 fun p hp => hp.eventually_analyticAt
    exact h1.inter h2
  let Ω : Set (ℂ × ℂ) :=
    {p | p.2 ∈ ball (0 : ℂ) ρ₀ ∧ ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ W}
  have hΩ_open : IsOpen Ω := rgt_open_star_subset hW_open
  have hΩ_star : ∀ p ∈ Ω, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ Ω := by
    rintro ⟨ε, t⟩ ⟨ht, hW_seg⟩ σ hσ
    refine ⟨?_, fun τ hτ => ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
      exact (mul_le_of_le_one_left (norm_nonneg t) hσ.2).trans_lt (mem_ball_zero_iff.1 ht)
    · have hprod : τ * σ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hτ.1 hσ.1, (mul_le_of_le_one_left hσ.1 hτ.2).trans hσ.2⟩
      have heq : (τ : ℂ) * ((σ : ℂ) * t) = ((τ * σ : ℝ) : ℂ) * t := by push_cast; ring
      rw [heq]; exact hW_seg (τ * σ) hprod
  have hΩ_zero : ∀ t ∈ ball (0 : ℂ) ρ₀, ((0 : ℂ), t) ∈ Ω := fun t ht =>
    ⟨ht, fun σ hσ => by
      have hst : (σ : ℂ) * t ∈ ball (0 : ℂ) ρ₀ := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
        exact (mul_le_of_le_one_left (norm_nonneg t) hσ.2).trans_lt (mem_ball_zero_iff.1 ht)
      exact ⟨hst, fun l k => rgt_trConnMat_analyticAt Λ C d B R hGraph hDen hCan hz hst l k⟩⟩
  have hA_diff : ∀ l k : Fin 6, DifferentiableOn ℂ (fun p => Amat p l k) Ω := fun l k p hp => by
    have h1 := (hp.2 1 ⟨zero_le_one, le_rfl⟩).2 l k
    have hp1 : (p.1, ((1 : ℝ) : ℂ) * p.2) = p := by simp
    rw [hp1] at h1
    exact h1.differentiableAt.differentiableWithinAt
  have hAT_diff : ∀ l k : Fin 6, DifferentiableOn ℂ (fun p => (-(Amat p).transpose) l k) Ω :=
    fun l k => (hA_diff k l).neg
  obtain ⟨Y, hY_diff, hY_init, hY_ode⟩ := C_holo_linear_ode_star ℂ Ω Amat hΩ_open hΩ_star hA_diff
  obtain ⟨Z, hZ_diff, hZ_init, hZ_ode⟩ := C_holo_linear_ode_star ℂ Ω (fun p => -(Amat p).transpose)
    hΩ_open hΩ_star hAT_diff
  let U : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε t => Y (ε, t)
  let Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun ε t => (Z (ε, t)).transpose
  have hUA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t) :=
    fun t ht a b => C_holo_osgood (ℂ × ℂ) Ω (fun p => Y p a b) hΩ_open (hY_diff a b) (0, t) (hΩ_zero t ht)
  have hUinvA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t) :=
    fun t ht a b => C_holo_osgood (ℂ × ℂ) Ω (fun p => Z p b a) hΩ_open (hZ_diff b a) (0, t) (hΩ_zero t ht)
  have hU0 : ∀ᶠ ε in 𝓝 (0 : ℂ), U ε 0 = 1 :=
    ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
      (hΩ_open.mem_nhds (hΩ_zero 0 (mem_ball_self hρ₀)))).mono fun ε hε => hY_init (ε, 0) hε
  have hUinv0 : ∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1 :=
    ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
      (hΩ_open.mem_nhds (hΩ_zero 0 (mem_ball_self hρ₀)))).mono fun ε hε => by
        dsimp only [Uinv]; rw [hZ_init (ε, 0) hε, Matrix.transpose_one]
  -- Entrywise derivative of `Uinv` on `Ω`: `(Uinv' a b) = (Uinv * A) a b`
  have hUinv_ode : ∀ p ∈ Ω, ∀ a b : Fin 6,
      HasDerivAt (fun s => Uinv p.1 s a b) ((Uinv p.1 p.2 * Amat p) a b) p.2 := by
    intro p hp a b
    have hZ := (rgt_hasDerivAt_pi_apply (hZ_ode p hp (Pi.single a 1))) b
    have heq : (fun s => (Z (p.1, s)).mulVec (Pi.single a 1) b) = fun s => Uinv p.1 s a b := funext fun s => by
      simp [Uinv, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq] at hZ
    refine hZ.congr_deriv ?_
    simp only [Uinv, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.transpose_apply, Pi.neg_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul, neg_neg]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- Entrywise derivative of `U` on `Ω`: `(U' a b) = -(A * U) a b`
  have hU_entry_ode : ∀ p ∈ Ω, ∀ a b : Fin 6,
      HasDerivAt (fun s => U p.1 s a b) (-((Amat p * U p.1 p.2) a b)) p.2 := by
    intro p hp a b
    have hY := (rgt_hasDerivAt_pi_apply (hY_ode p hp (Pi.single b 1))) a
    have heq : (fun s => (Y (p.1, s)).mulVec (Pi.single b 1) a) = fun s => U p.1 s a b := funext fun s => by
      simp [U, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq] at hY
    refine hY.congr_deriv ?_
    simp [U, Matrix.mul_apply]
  -- Product `Uinv * U = 1` and `U * Uinv = 1` near `(0, t)` for every `t ∈ ball 0 ρ₀`
  have hprod_id : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
      Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 := by
    intro t ht
    let ρ' : ℝ := (‖t‖ + ρ₀) / 2
    have ht_lt : ‖t‖ < ρ' := by dsimp only [ρ']; linarith [mem_ball_zero_iff.1 ht]
    have hρ'_lt : ρ' < ρ₀ := by dsimp only [ρ']; linarith [mem_ball_zero_iff.1 ht]
    have hρ'_pos : 0 < ρ' := (norm_nonneg t).trans_lt ht_lt
    have hsub : ({(0 : ℂ)} : Set ℂ) ×ˢ closedBall (0 : ℂ) ρ' ⊆ Ω := by
      rintro ⟨ε, s⟩ ⟨hε, hs⟩
      rw [Set.mem_singleton_iff] at hε; subst hε
      exact hΩ_zero s (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hs).trans_lt hρ'_lt))
    obtain ⟨Uε, Vs, hUε_open, _, h0U, hcbV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) ρ') hΩ_open hsub
    have hnhds : Uε ×ˢ ball (0 : ℂ) ρ' ∈ 𝓝 ((0 : ℂ), t) :=
      (hUε_open.prod isOpen_ball).mem_nhds ⟨h0U rfl, mem_ball_zero_iff.2 ht_lt⟩
    refine Filter.eventually_of_mem hnhds fun ⟨ε, s⟩ ⟨hεU, hsB⟩ => ?_
    have hball_in : ∀ w ∈ ball (0 : ℂ) ρ', (ε, w) ∈ Ω := fun w hw =>
      hUV (Set.mk_mem_prod hεU (hcbV (Metric.ball_subset_closedBall hw)))
    have hLU : Uinv ε s * U ε s = 1 := by
      ext a b
      have hd_prod : ∀ w ∈ ball (0 : ℂ) ρ', HasDerivAt (fun y => (Uinv ε y * U ε y) a b) 0 w := by
        intro w hw
        have hd : HasDerivAt (fun y => ∑ k : Fin 6, Uinv ε y a k * U ε y k b)
            (∑ k : Fin 6, ((Uinv ε w * Amat (ε, w)) a k * U ε w k b +
              Uinv ε w a k * -(Amat (ε, w) * U ε w) k b)) w :=
          HasDerivAt.fun_sum fun k _ =>
            (hUinv_ode (ε, w) (hball_in w hw) a k).fun_mul (hU_entry_ode (ε, w) (hball_in w hw) k b)
        refine hd.congr_deriv ?_
        simp only [Matrix.mul_apply, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hswap : (∑ m : Fin 6, ∑ k : Fin 6, Uinv ε w a m * Amat (ε, w) m k * U ε w k b) =
            ∑ k : Fin 6, ∑ m : Fin 6, Uinv ε w a k * (Amat (ε, w) k m * U ε w m b) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
        rw [hswap, add_neg_cancel]
      have hconst := hJC.2.1.2.2.2.2.1 hρ'_pos (f := fun w => (Uinv ε w * U ε w) a b)
        (fun w hw => (hd_prod w hw).differentiableAt)
        (fun w hw => (hd_prod w hw).deriv) s hsB
      rw [hconst]
      have h0in : (ε, (0 : ℂ)) ∈ Ω := hball_in 0 (mem_ball_self hρ'_pos)
      have hU0ε : U ε 0 = 1 := hY_init (ε, 0) h0in
      have hUi0ε : Uinv ε 0 = 1 := by dsimp only [Uinv]; rw [hZ_init (ε, 0) h0in, Matrix.transpose_one]
      rw [hU0ε, hUi0ε, Matrix.one_mul]
    have hRU : U ε s * Uinv ε s = 1 := by
      have hinv : (U ε s)⁻¹ = Uinv ε s := Matrix.inv_eq_left_inv hLU
      have hdet : (U ε s).det ≠ 0 := by
        intro h0
        have hd := congrArg Matrix.det hLU
        rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
        exact zero_ne_one hd
      rw [← hinv]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
    exact ⟨hLU, hRU⟩
  refine ⟨U, Uinv, ⟨?_, hU0, ?_⟩, hUinvA, hUinv0, ?_⟩
  · intro t ht a b; rw [hCan.2.2.1] at ht; exact hUA t ht a b
  · intro t ht; rw [hCan.2.2.1] at ht
    filter_upwards [hΩ_open.mem_nhds (hΩ_zero t ht)] with p hp u
    have hode := hY_ode p hp u
    refine hode.congr_deriv ?_
    rw [← Matrix.mulVec_mulVec, trConnMat_mulVec]
  · intro t ht
    filter_upwards [hprod_id t ht, hΩ_open.mem_nhds (hΩ_zero t ht)] with p ⟨hLU, hRU⟩ hp
    exact ⟨hLU, hRU, hUinv_ode p hp⟩

/-- Master uniqueness modulo `ε^(N+2)` for canonical tractor parallel transport:
if `w(ε, t)` is jointly analytic on `ball 0 ρ₀` and solves `w' + trConn(w) ≡ 0 (mod ε^(N+2))`,
then `U_z ε t · w ε 0 ≡ w ε t (mod ε^(N+2))` for every `t ∈ ball 0 ρ₀`. -/
private theorem strict_transport_jet_unique [RayTransHyp T_4_2_tractor_linear] [RayTransHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (Λ : ℂ) (R : SourceStageReadout) (i : K5Chart) (z : P9Pt)
    (U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hUA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t))
    (hUinvA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t))
    (hUinv0 : ∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1)
    (hUinv_prop : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
      Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
      ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
        ((Uinv p.1 p.2 * trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
          (deriv (R.lift.rayPoint p.1 i z) p.2)) a b) p.2)
    (w : ℂ → ℂ → Fin 6 → ℂ)
    (hwA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ q : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => w p.1 p.2 q) (0, t))
    (hw_ode : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ q : Fin 6,
      jetTrunc (N + 1) (fun ε => deriv (fun s => w ε s q) t +
        trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z t)
          (deriv (R.lift.rayPoint ε i z) t) (w ε t) q) = 0)
    (hAmat_A : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ l k : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ =>
      trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
        (deriv (R.lift.rayPoint p.1 i z) p.2) l k) (0, t))
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) (q : Fin 6) :
    jetTrunc (N + 1) (fun ε => ((U ε t).mulVec (w ε 0)) q) =
      jetTrunc (N + 1) (fun ε => w ε t q) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  let v : ℂ → ℂ → Fin 6 → ℂ := fun ε s => (Uinv ε s).mulVec (w ε s)
  have hvA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => v p.1 p.2 a) (0, s) :=
    fun s hs a => Finset.analyticAt_fun_sum Finset.univ fun b _ => (hUinvA s hs a b).fun_mul (hwA s hs b)
  have hv_const : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ a : Fin 6,
      jetTrunc (N + 1) (fun ε => v ε s a - w ε 0 a) = 0 := by
    intro s hs a
    have hFA : ∀ u ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => v p.1 p.2 a - w p.1 0 a) (0, u) :=
      fun u hu => (hvA u hu a).fun_sub
        (AnalyticAt.comp (g := fun ε => w ε 0 a) (f := Prod.fst) (rgt_slice_eps (hwA 0 (mem_ball_self hρ₀) a))
          analyticAt_fst)
    have hF0 : jetTrunc (N + 1) (fun ε => v ε 0 a - w ε 0 a) = 0 := by
      have hev : (fun ε => v ε 0 a - w ε 0 a) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
        hUinv0.mono fun ε hε => by dsimp only [v]; rw [hε, Matrix.one_mulVec, sub_self]
      rw [hJC.1.2.1 (N + 1) hev]; exact hJC.1.2.2.2.1 (N + 1)
    have hFd : ∀ u ∈ ball (0 : ℂ) ρ₀, jetTrunc (N + 1) (fun ε => deriv (fun s' => v ε s' a - w ε 0 a) u) = 0 := by
      intro u hu
      have hev : (fun ε => deriv (fun s' => v ε s' a - w ε 0 a) u) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ k : Fin 6, Uinv ε u a k *
            (deriv (fun s' => w ε s' k) u +
              trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z u)
                (deriv (R.lift.rayPoint ε i z) u) (w ε u) k) := by
        have h1 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => u) 0)).eventually
          (hUinv_prop u hu)
        have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ b : Fin 6, AnalyticAt ℂ (fun s' => w ε s' b) u := by
          rw [Filter.eventually_all]; intro b
          exact ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => u) 0)).eventually
            (hwA u hu b).eventually_analyticAt).mono fun ε hε => rgt_slice_snd hε
        filter_upwards [h1, h2] with ε ⟨_, _, hUi_d⟩ hw_d
        have hdv : HasDerivAt (fun s' => v ε s' a)
            (∑ b : Fin 6, ((Uinv ε u * trConnMat (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z u)
                (deriv (R.lift.rayPoint ε i z) u)) a b * w ε u b +
              Uinv ε u a b * deriv (fun s' => w ε s' b) u)) u := by
          change HasDerivAt (fun s' => ∑ b : Fin 6, Uinv ε s' a b * w ε s' b) _ u
          exact HasDerivAt.fun_sum fun b _ => (hUi_d a b).mul (hw_d b).differentiableAt.hasDerivAt
        have hsub := hdv.sub_const (w ε 0 a)
        rw [hsub.deriv]
        have htr : ∀ k : Fin 6, trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z u)
            (deriv (R.lift.rayPoint ε i z) u) (w ε u) k =
            ∑ b : Fin 6, trConnMat (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z u)
              (deriv (R.lift.rayPoint ε i z) u) k b * w ε u b :=
          fun k => congrFun (trConnMat_mulVec _ _ _ _ _).symm k
        simp_rw [htr, mul_add, Finset.sum_add_distrib, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [add_comm]; congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
      have htermA : ∀ k : Fin 6, AnalyticAt ℂ (fun ε => deriv (fun s' => w ε s' k) u +
          trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z u)
            (deriv (R.lift.rayPoint ε i z) u) (w ε u) k) 0 := fun k => by
        have htr_pt : ∀ ε, trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z u)
            (deriv (R.lift.rayPoint ε i z) u) (w ε u) k =
            ∑ b : Fin 6, trConnMat (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z u)
              (deriv (R.lift.rayPoint ε i z) u) k b * w ε u b :=
          fun ε => congrFun (trConnMat_mulVec _ _ _ _ _).symm k
        simp_rw [htr_pt]
        exact (rgt_slice_eps (hJC.2.1.2.1 (hwA u hu k))).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
            (rgt_slice_eps (hAmat_A u hu k b)).fun_mul (rgt_slice_eps (hwA u hu b)))
      rw [hJC.1.2.1 (N + 1) hev,
        hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun k _ =>
          (rgt_slice_eps (hUinvA u hu a k)).fun_mul (htermA k))]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (rgt_slice_eps (hUinvA u hu a k)) (htermA k),
        hw_ode u hu k, mul_zero]
    exact hJC.2.1.2.2.2.2.2.1 (N + 1) hρ₀ hFA hF0 hFd s hs
  have hv_eq : ∀ a : Fin 6, jetTrunc (N + 1) (fun ε => v ε t a) = jetTrunc (N + 1) (fun ε => w ε 0 a) := fun a =>
    sub_eq_zero.1 ((hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (rgt_slice_eps (hvA t ht a))
      (rgt_slice_eps (hwA 0 (mem_ball_self hρ₀) a))).symm.trans (hv_const t ht a))
  have hw_rec : (fun ε => w ε t q) =ᶠ[𝓝 (0 : ℂ)] fun ε => ((U ε t).mulVec (v ε t)) q :=
    ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t) 0)).eventually
      (hUinv_prop t ht)).mono fun ε ⟨_, hRU, _⟩ => by
        dsimp only [v, id] at hRU ⊢
        rw [Matrix.mulVec_mulVec, hRU, Matrix.one_mulVec]
  rw [hJC.1.2.1 (N + 1) hw_rec]
  simp only [Matrix.mulVec, dotProduct]
  rw [hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun a _ =>
        (rgt_slice_eps (hUA t ht q a)).fun_mul (rgt_slice_eps (hwA 0 (mem_ball_self hρ₀) a))),
      hJC.1.2.2.2.2.2.2.2.2.2.1 (N + 1) Finset.univ _ (fun a _ =>
        (rgt_slice_eps (hUA t ht q a)).fun_mul (rgt_slice_eps (hvA t ht a)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hJC.1.2.2.2.2.2.2.1 (N + 1) (rgt_slice_eps (hUA t ht q a)) (rgt_slice_eps (hwA 0 (mem_ball_self hρ₀) a)),
    hJC.1.2.2.2.2.2.2.1 (N + 1) (rgt_slice_eps (hUA t ht q a)) (rgt_slice_eps (hvA t ht a)),
    hv_eq a]

/-! ### Section 5: Four Per-Ray Parallel Transport Corollaries -/

/-- M1-6a along a source ray: `U_zᵀ * trFormMatAt(g_phys(x_z(t))) * U_z ≡ trFormMatAt(g_phys(x_z(0)))`. -/
private theorem strict_transport_preserves_form [RayTransHyp T_4_2_tractor_linear] [RayTransHyp T_4_tractor_form_parallel] [RayTransHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    {U : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (hU : IsSourceRayTractorTransport Λ R i z U)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) (a b : Fin 6) :
    jetTrunc (N + 1) (fun ε => ((U ε t).transpose *
        trFormMatAt (R.lift.rawMetric ε (R.lift.rayPoint ε i z t)) * U ε t) a b) =
      jetTrunc (N + 1) (fun ε => trFormMatAt (R.lift.rawMetric ε (R.lift.rayPoint ε i z 0)) a b) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  let x := fun ε s => R.lift.rayPoint ε i z s
  let H := fun ε s => trFormMatAt (R.lift.rawMetric ε (x ε s))
  let F : ℂ → ℂ → ℂ := fun ε s =>
    trFormAt (R.lift.rawMetric ε (x ε s)) ((U ε s).mulVec (Pi.single a 1)) ((U ε s).mulVec (Pi.single b 1)) -
    trFormAt (R.lift.rawMetric ε (x ε 0)) (Pi.single a 1) (Pi.single b 1)
  have hF_eq : ∀ ε s, ((U ε s).transpose * H ε s * U ε s) a b =
      trFormAt (R.lift.rawMetric ε (x ε s)) ((U ε s).mulVec (Pi.single a 1)) ((U ε s).mulVec (Pi.single b 1)) := by
    intro ε s
    rw [← C_4_2_tractor_linear.2.1]
    simp only [bundleForm, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hH_eq : ∀ ε, H ε 0 a b = trFormAt (R.lift.rawMetric ε (x ε 0)) (Pi.single a 1) (Pi.single b 1) :=
    fun _ => rfl
  have hxA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ p : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 p) (0, s) :=
    fun s hs p => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) s (by rw [hCan.2.2.1]; exact hs)).1 p
  have hgxA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ p q : Index,
      AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rawMetric v.1 (x v.1 v.2) p q) (0, s) := fun s hs p q =>
    AnalyticAt.comp (g := fun u : ℂ × MPt => R.lift.rawMetric u.1 u.2 p q)
      (f := fun v : ℂ × ℂ => (v.1, x v.1 v.2))
      ((hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2)).2 p q)
      (analyticAt_fst.prod (AnalyticAt.pi (hxA s hs)))
  have hUA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ l k : Fin 6, AnalyticAt ℂ (fun v : ℂ × ℂ => U v.1 v.2 l k) (0, s) :=
    fun s hs l k => hU.1 s (by rw [hCan.2.2.1]; exact hs) l k
  have htrF_A : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun v : ℂ × ℂ =>
      trFormAt (R.lift.rawMetric v.1 (x v.1 v.2)) ((U v.1 v.2).mulVec (Pi.single a 1))
        ((U v.1 v.2).mulVec (Pi.single b 1))) (0, s) := by
    intro s hs
    have hrw : (fun v : ℂ × ℂ => trFormAt (R.lift.rawMetric v.1 (x v.1 v.2))
          ((U v.1 v.2).mulVec (Pi.single a 1)) ((U v.1 v.2).mulVec (Pi.single b 1))) =
        fun v => U v.1 v.2 0 a * U v.1 v.2 5 b + U v.1 v.2 5 a * U v.1 v.2 0 b +
          ∑ p : Index, U v.1 v.2 (trIdx p) a *
            ∑ q : Index, R.lift.rawMetric v.1 (x v.1 v.2) p q * U v.1 v.2 (trIdx q) b :=
      funext fun v => by simp [trFormAt, metricPair, trMu, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hrw]
    exact (((hUA s hs 0 a).fun_mul (hUA s hs 5 b)).fun_add ((hUA s hs 5 a).fun_mul (hUA s hs 0 b))).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        (hUA s hs (trIdx p) a).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun q _ =>
          (hgxA s hs p q).fun_mul (hUA s hs (trIdx q) b)))
  have hFA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun v : ℂ × ℂ => F v.1 v.2) (0, s) := fun s hs =>
    (htrF_A s hs).fun_sub (AnalyticAt.comp (g := fun ε => trFormAt (R.lift.rawMetric ε (x ε 0)) (Pi.single a 1) (Pi.single b 1))
      (f := Prod.fst) (by
        have h0 := rgt_slice_eps (htrF_A 0 (mem_ball_self hρ₀))
        refine h0.congr ?_
        exact hU.2.1.mono fun ε hε => by dsimp only; rw [hε, Matrix.one_mulVec, Matrix.one_mulVec]) analyticAt_fst)
  have hF0 : jetTrunc (N + 1) (fun ε => F ε 0) = 0 := by
    have hev : (fun ε => F ε 0) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
      hU.2.1.mono fun ε hε => by dsimp only [F]; rw [hε, Matrix.one_mulVec, Matrix.one_mulVec, sub_self]
    rw [hJC.1.2.1 (N + 1) hev]; exact hJC.1.2.2.2.1 (N + 1)
  have hFd : ∀ s ∈ ball (0 : ℂ) ρ₀, jetTrunc (N + 1) (fun ε => deriv (F ε) s) = 0 := by
    intro s hs
    have hxs_in : x 0 s ∈ ball (0 : MPt) r_pt := (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2
    have hxs_eps : AnalyticAt ℂ (fun ε => x ε s) 0 := AnalyticAt.pi fun p => rgt_slice_eps (hxA s hs p)
    have hg_det0 : (R.lift.rawMetric 0 (x 0 s)).det ≠ 0 := by
      have hAdet := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.1 _ (by rw [hCan.1]; exact hxs_in)).1
      have hd0 := (hDen _ hxs_in).2.1
      have hraw_eq : R.lift.rawMetric 0 (x 0 s) = (d 0 (x 0 s) ^ 2)⁻¹ • R.lift.auxMetric 0 (x 0 s) := by
        rw [hCan.2.2.2.2.2.2.1, hCan.2.2.2.2.2.1]; rfl
      rw [hraw_eq, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero 2 hd0))) hAdet
    have hev_zero : (fun ε => deriv (F ε) s) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      have h1 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
        (hU.2.2 s (by rw [hCan.2.2.1]; exact hs))
      have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), (R.lift.rawMetric ε (x ε s)).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det (fun ε => R.lift.rawMetric ε (x ε s))
          (fun p q => rgt_slice_eps (hgxA s hs p q))).continuousAt.eventually_ne hg_det0
      have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ p q : Index, DifferentiableAt ℂ (fun y => R.lift.rawMetric ε y p q) (x ε s) := by
        rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
        exact ((continuousAt_id.prodMk hxs_eps.continuousAt).eventually
          ((hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.1 _ (by rw [hCan.1]; exact hxs_in)).2 p q).eventually_analyticAt).mono
          fun ε hε => (rgt_slice_space hε).differentiableAt
      have h4 : ∀ᶠ ε in 𝓝 (0 : ℂ), DifferentiableAt ℂ (x ε) s :=
        ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
          (AnalyticAt.pi (hxA s hs)).eventually_analyticAt).mono fun ε hε => (rgt_slice_snd hε).differentiableAt
      filter_upwards [h1, h2, h3, h4] with ε hode hdetε hgdiff hx_diff
      let u1 := (U ε s).mulVec (Pi.single a 1)
      let u2 := (U ε s).mulVec (Pi.single b 1)
      have hdu1 := hode (Pi.single a 1)
      have hdu2 := hode (Pi.single b 1)
      have hpar := C_4_tractor_form_parallel (ε * Λ) (R.lift.rawMetric ε) (x ε s) hdetε
        (Filter.Eventually.of_forall fun y p q => hCan.2.2.2.2.2.2.2.2.2.2.2.1 ε y p q)
        hgdiff (deriv (x ε) s) u1 u2
      -- Differentiate `s' ↦ trFormAt (g (x s')) (U s' e_a) (U s' e_b)` at `s`
      have hd_g : HasDerivAt (fun s' => u1 0 * u2 5 + u1 5 * u2 0 + metricPair (R.lift.rawMetric ε (x ε s')) (trMu u1) (trMu u2))
          (fderiv ℂ (fun y => u1 0 * u2 5 + u1 5 * u2 0 + metricPair (R.lift.rawMetric ε y) (trMu u1) (trMu u2))
            (x ε s) (deriv (x ε) s)) s := by
        have hdiff_f : DifferentiableAt ℂ (fun y => u1 0 * u2 5 + u1 5 * u2 0 +
            metricPair (R.lift.rawMetric ε y) (trMu u1) (trMu u2)) (x ε s) := by
          unfold metricPair Matrix.mulVec dotProduct
          exact (differentiableAt_const _).fun_add (DifferentiableAt.fun_sum fun p _ =>
            (differentiableAt_const _).fun_mul (DifferentiableAt.fun_sum fun q _ =>
              (hgdiff p q).fun_mul (differentiableAt_const _)))
        exact hdiff_f.hasFDerivAt.comp_hasDerivAt s hx_diff.hasDerivAt
      have hd_05 : HasDerivAt (fun s' => ((U ε s').mulVec (Pi.single a 1)) 0 * ((U ε s').mulVec (Pi.single b 1)) 5 +
            ((U ε s').mulVec (Pi.single a 1)) 5 * ((U ε s').mulVec (Pi.single b 1)) 0)
          (((-trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u1) 0 * u2 5 +
            u1 0 * (-trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u2) 5) +
           ((-trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u1) 5 * u2 0 +
            u1 5 * (-trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u2) 0)) s :=
        (((rgt_hasDerivAt_pi_apply hdu1 0).mul (rgt_hasDerivAt_pi_apply hdu2 5)).add
          ((rgt_hasDerivAt_pi_apply hdu1 5).mul (rgt_hasDerivAt_pi_apply hdu2 0)))
      have hd_mp : HasDerivAt (fun s' => metricPair (R.lift.rawMetric ε (x ε s'))
            (trMu ((U ε s').mulVec (Pi.single a 1))) (trMu ((U ε s').mulVec (Pi.single b 1))))
          (∑ p : Index, ∑ q : Index,
            ((-trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u1) (trIdx p) *
              (R.lift.rawMetric ε (x ε s) p q * u2 (trIdx q)) +
            u1 (trIdx p) * ((fderiv ℂ (fun y => R.lift.rawMetric ε y p q) (x ε s) (deriv (x ε) s) * u2 (trIdx q)) +
              R.lift.rawMetric ε (x ε s) p q *
                (-trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u2) (trIdx q)))) s := by
        have hmp_rw : (fun s' => metricPair (R.lift.rawMetric ε (x ε s'))
              (trMu ((U ε s').mulVec (Pi.single a 1))) (trMu ((U ε s').mulVec (Pi.single b 1)))) =
            fun s' => ∑ p : Index, ∑ q : Index, ((U ε s').mulVec (Pi.single a 1)) (trIdx p) *
              (R.lift.rawMetric ε (x ε s') p q * ((U ε s').mulVec (Pi.single b 1)) (trIdx q)) :=
          funext fun s' => by simp [metricPair, trMu, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [hmp_rw]
        exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
          (rgt_hasDerivAt_pi_apply hdu1 (trIdx p)).mul
            (((hgdiff p q).hasFDerivAt.comp_hasDerivAt s hx_diff.hasDerivAt).mul
              (rgt_hasDerivAt_pi_apply hdu2 (trIdx q)))
      have hd_dg : fderiv ℂ (fun y => u1 0 * u2 5 + u1 5 * u2 0 + metricPair (R.lift.rawMetric ε y) (trMu u1) (trMu u2))
            (x ε s) (deriv (x ε) s) =
          ∑ p : Index, ∑ q : Index, u1 (trIdx p) *
            (fderiv ℂ (fun y => R.lift.rawMetric ε y p q) (x ε s) (deriv (x ε) s) * u2 (trIdx q)) := by
        have h2 : HasDerivAt (fun s' => u1 0 * u2 5 + u1 5 * u2 0 +
              metricPair (R.lift.rawMetric ε (x ε s')) (trMu u1) (trMu u2))
            (∑ p : Index, ∑ q : Index, u1 (trIdx p) *
              (fderiv ℂ (fun y => R.lift.rawMetric ε y p q) (x ε s) (deriv (x ε) s) * u2 (trIdx q))) s := by
          have hrw : (fun s' => u1 0 * u2 5 + u1 5 * u2 0 +
                metricPair (R.lift.rawMetric ε (x ε s')) (trMu u1) (trMu u2)) =
              fun s' => (u1 0 * u2 5 + u1 5 * u2 0) +
                ∑ p : Index, ∑ q : Index, u1 (trIdx p) * (R.lift.rawMetric ε (x ε s') p q * u2 (trIdx q)) :=
            funext fun s' => by simp [metricPair, trMu, Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [hrw]
          exact (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
            (((hgdiff p q).hasFDerivAt.comp_hasDerivAt s hx_diff.hasDerivAt).mul_const (u2 (trIdx q))).const_mul (u1 (trIdx p))).const_add _
        exact hd_g.unique h2
      have hd_F : HasDerivAt (F ε) 0 s := by
        have hsum := (hd_05.add hd_mp).sub (hasDerivAt_const s (trFormAt (R.lift.rawMetric ε (x ε 0)) (Pi.single a 1) (Pi.single b 1)))
        refine hsum.congr_deriv ?_
        rw [sub_zero]
        have hmp1 : metricPair (R.lift.rawMetric ε (x ε s)) (trMu (trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u1)) (trMu u2) =
            ∑ p : Index, ∑ q : Index, (trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u1) (trIdx p) *
              (R.lift.rawMetric ε (x ε s) p q * u2 (trIdx q)) := by
          simp [metricPair, trMu, Matrix.mulVec, dotProduct, Finset.mul_sum]
        have hmp2 : metricPair (R.lift.rawMetric ε (x ε s)) (trMu u1) (trMu (trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u2)) =
            ∑ p : Index, ∑ q : Index, u1 (trIdx p) *
              (R.lift.rawMetric ε (x ε s) p q * (trConn (ε * Λ) (R.lift.rawMetric ε) (x ε s) (deriv (x ε) s) u2) (trIdx q)) := by
          simp [metricPair, trMu, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [hd_dg, hmp1, hmp2] at hpar
        simp only [Pi.neg_apply, neg_mul, mul_neg, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        linear_combination hpar
      exact hd_F.deriv
    rw [hJC.1.2.1 (N + 1) hev_zero]; exact hJC.1.2.2.2.1 (N + 1)
  have hball0 := hJC.2.1.2.2.2.2.2.1 (N + 1) hρ₀ hFA hF0 hFd t ht
  have hA1 := rgt_slice_eps (htrF_A t ht)
  have hA2 : AnalyticAt ℂ (fun ε => trFormAt (R.lift.rawMetric ε (x ε 0)) (Pi.single a 1) (Pi.single b 1)) 0 :=
    (rgt_slice_eps (htrF_A 0 (mem_ball_self hρ₀))).congr (hU.2.1.mono fun ε hε => by
      dsimp only; rw [hε, Matrix.one_mulVec, Matrix.one_mulVec])
  change jetTrunc (N + 1) (fun ε => ((U ε t).transpose * H ε t * U ε t) a b) =
    jetTrunc (N + 1) (fun ε => H ε 0 a b)
  simp_rw [hF_eq, hH_eq]
  exact sub_eq_zero.1 ((hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hA1 hA2).symm.trans hball0)

/-- M1-6b along a source ray: `U_z ε t · trI (ε * Λ) ≡ trI (ε * Λ) (mod ε^(N+2))`. -/
private theorem strict_transport_preserves_trI [RayTransHyp T_4_2_tractor_const_data] [RayTransHyp T_4_2_tractor_linear] [RayTransHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    {U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (hUA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t))
    (hUinvA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t))
    (hUinv0 : ∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1)
    (hUinv_prop : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
      Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
      ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
        ((Uinv p.1 p.2 * trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
          (deriv (R.lift.rayPoint p.1 i z) p.2)) a b) p.2)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) (q : Fin 6) :
    jetTrunc (N + 1) (fun ε => ((U ε t).mulVec (trI (ε * Λ))) q) =
      jetTrunc (N + 1) (fun ε => trI (ε * Λ) q) := by
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have htrI_zero : ∀ ε s l, trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
      (deriv (R.lift.rayPoint ε i z) s) (trI (ε * Λ)) l = 0 := by
    intro ε s l
    have h1 := C_4_2_tractor_const_data.1 1 (-(ε * Λ) / 6) 0
    unfold trConn trI
    rw [h1.1, h1.2.1, h1.2.2]
    have hmp : metricPair (R.lift.rawMetric ε (R.lift.rayPoint ε i z s)) (deriv (R.lift.rayPoint ε i z) s) 0 = 0 := by
      simp [metricPair]
    have hch : christoffelAction (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s) (deriv (R.lift.rayPoint ε i z) s) 0 = 0 := by
      funext m; simp [christoffelAction]
    have hsc : (ε * Λ) / 6 * 1 + -(ε * Λ) / 6 = 0 := by ring
    rw [hmp, hch, hsc, neg_zero, mul_zero, zero_smul, zero_add]
    unfold trVec; split_ifs <;> rfl
  exact strict_transport_jet_unique hρ₀ Λ R i z U Uinv hUA hUinvA hUinv0 hUinv_prop
    (fun ε _ => trI (ε * Λ))
    (fun s _ l => by
      fin_cases l
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
      · exact ((analyticAt_fst.fun_mul analyticAt_const).fun_neg).div_const)
    (fun s _ l => by
      simp_rw [deriv_const, zero_add, htrI_zero]
      exact hJC.1.2.2.2.1 (N + 1))
    (fun s hs l k => rgt_trConnMat_analyticAt Λ C d B R hGraph hDen hCan hz hs l k)
    ht q

/-- Physical velocity parallel transport along a source ray:
`U_z ε t · trTheta (k_phys ε 0) ≡ trTheta (k_phys ε t) (mod ε^(N+2))`. -/
private theorem strict_transport_trTheta_phys [RayTransHyp T_4_2_tractor_const_data] [RayTransHyp T_4_2_tractor_linear] [RayTransHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    {U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (hUA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t))
    (hUinvA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t))
    (hUinv0 : ∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1)
    (hUinv_prop : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
      Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
      ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
        ((Uinv p.1 p.2 * trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
          (deriv (R.lift.rayPoint p.1 i z) p.2)) a b) p.2)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) (q : Fin 6) :
    let k_phys : ℂ → ℂ → MPt := fun ε s =>
      R.lift.density ε (R.lift.rayPoint ε i z s) ^ 2 • deriv (R.lift.rayPoint ε i z) s
    jetTrunc (N + 1) (fun ε => ((U ε t).mulVec (trTheta (k_phys ε 0))) q) =
      jetTrunc (N + 1) (fun ε => trTheta (k_phys ε t) q) := by
  intro k_phys
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have hkA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ l : Fin 6,
      AnalyticAt ℂ (fun p : ℂ × ℂ => trTheta (k_phys p.1 p.2) l) (0, s) := by
    intro s hs l
    have hxA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (0, s) := fun a =>
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) s (by rw [hCan.2.2.1]; exact hs)).1 a
    have hxdA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (R.lift.rayPoint v.1 i z) v.2 a) (0, s) := fun a => by
      refine (hJC.2.1.2.1 (hxA a)).congr ?_
      have hev : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, s), ∀ c : Index, AnalyticAt ℂ (fun u => R.lift.rayPoint v.1 i z u c) v.2 := by
        rw [Filter.eventually_all]; intro c
        exact (hxA c).eventually_analyticAt.mono fun v hv => rgt_slice_snd hv
      exact hev.mono fun v hv =>
        (congrFun (hJC.2.1.1 fun c => (hv c).differentiableAt.hasDerivAt).deriv a).symm
    have hdA : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.density p.1 (R.lift.rayPoint p.1 i z p.2)) (0, s) := by
      rw [hCan.2.2.2.2.1]
      exact AnalyticAt.comp (g := fun u : ℂ × MPt => d u.1 u.2) (f := fun p : ℂ × ℂ => (p.1, R.lift.rayPoint p.1 i z p.2))
        (hDen _ (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2).1
        (analyticAt_fst.prod (AnalyticAt.pi hxA))
    fin_cases l
    · exact analyticAt_const
    · exact (hdA.pow 2).fun_mul (hxdA (0, 0))
    · exact (hdA.pow 2).fun_mul (hxdA (0, 1))
    · exact (hdA.pow 2).fun_mul (hxdA (1, 0))
    · exact (hdA.pow 2).fun_mul (hxdA (1, 1))
    · exact analyticAt_const
  exact strict_transport_jet_unique hρ₀ Λ R i z U Uinv hUA hUinvA hUinv0 hUinv_prop
    (fun ε s => trTheta (k_phys ε s)) hkA
    (fun s hs l => strict_phys_velocity_parallel_ode Λ C d B R hGraph hDen hCan hz hs l)
    (fun s hs l k => rgt_trConnMat_analyticAt Λ C d B R hGraph hDen hCan hz hs l k)
    ht q

/-- Position tractor parallel transport along a source ray:
`U_z ε t · (trX + sourceReadoutAffineOffset R ε i z t • trTheta (k_phys ε 0)) ≡ trX (mod ε^(N+2))`. -/
private theorem strict_transport_position_eq_trX [RayTransHyp T_4_2_tractor_const_data] [RayTransHyp T_4_2_tractor_linear] [RayTransHyp T_5_ft14_step_jet_calculus_v1] [RayTransHyp T_5_ft14_step_optical_ode_v1] {N : ℕ} {P : GenerationPresentation}
    (Λ : ℂ) (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout)
    (hGraph : FT14LightStageGraphHyp P C r_pt r_dir ρ₀)
    (hDen : FT14LightStageDensityHyp C r_pt d)
    (hCan : FT14CanonicalReadoutData C r_pt r_dir ρ₀ d B R)
    (hP0 : ∀ x ∈ ball (0 : MPt) r_pt, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (R.lift.rawMetric ε) x b c) = 0)
    {i : K5Chart} {z : P9Pt} (hz : z ∈ C.chart i)
    {U Uinv : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    (hUA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => U p.1 p.2 a b) (0, t))
    (hUinvA : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ a b : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => Uinv p.1 p.2 a b) (0, t))
    (hUinv0 : ∀ᶠ ε in 𝓝 (0 : ℂ), Uinv ε 0 = 1)
    (hUinv_prop : ∀ t ∈ ball (0 : ℂ) ρ₀, ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t),
      Uinv p.1 p.2 * U p.1 p.2 = 1 ∧ U p.1 p.2 * Uinv p.1 p.2 = 1 ∧
      ∀ a b : Fin 6, HasDerivAt (fun s => Uinv p.1 s a b)
        ((Uinv p.1 p.2 * trConnMat (p.1 * Λ) (R.lift.rawMetric p.1) (R.lift.rayPoint p.1 i z p.2)
          (deriv (R.lift.rayPoint p.1 i z) p.2)) a b) p.2)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ₀) (q : Fin 6) :
    let k_phys : ℂ → ℂ → MPt := fun ε s =>
      R.lift.density ε (R.lift.rayPoint ε i z s) ^ 2 • deriv (R.lift.rayPoint ε i z) s
    jetTrunc (N + 1) (fun ε =>
        ((U ε t).mulVec (trX + sourceReadoutAffineOffset R ε i z t • trTheta (k_phys ε 0))) q) =
      jetTrunc (N + 1) (fun _ => trX q) := by
  intro k_phys
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have hEv := C_5_ft14_step_optical_ode_v1.1 C d B R hGraph hDen hCan hP0 hz
  let α : ℂ → ℂ → ℂ := fun ε s => sourceReadoutAffineOffset R ε i z s
  let wY : ℂ → ℂ → Fin 6 → ℂ := fun ε s => trX - α ε s • trTheta (k_phys ε s)
  have hαA : ∀ s ∈ ball (0 : ℂ) ρ₀, AnalyticAt ℂ (fun p : ℂ × ℂ => α p.1 p.2) (0, s) := by
    intro s hs
    have hσ0A : AnalyticAt ℂ (fun p : ℂ × ℂ => sourceRayDensity R.lift p.1 i z 0) (0, s) :=
      AnalyticAt.comp (g := fun ε => sourceRayDensity R.lift ε i z 0) (f := Prod.fst)
        (rgt_slice_eps (hEv 0 (mem_ball_self hρ₀)).1) analyticAt_fst
    exact ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) s (by rw [hCan.2.2.1]; exact hs)).2.2.1 0 1).fun_div
      (hσ0A.fun_mul (hEv s hs).1) (mul_ne_zero (hEv 0 (mem_ball_self hρ₀)).2.1 (hEv s hs).2.1)
  have hkA : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ l : Fin 6,
      AnalyticAt ℂ (fun p : ℂ × ℂ => trTheta (k_phys p.1 p.2) l) (0, s) := by
    intro s hs l
    have hxA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (0, s) := fun a =>
      (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) s (by rw [hCan.2.2.1]; exact hs)).1 a
    have hxdA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (R.lift.rayPoint v.1 i z) v.2 a) (0, s) := fun a => by
      refine (hJC.2.1.2.1 (hxA a)).congr ?_
      have hev : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, s), ∀ c : Index, AnalyticAt ℂ (fun u => R.lift.rayPoint v.1 i z u c) v.2 := by
        rw [Filter.eventually_all]; intro c
        exact (hxA c).eventually_analyticAt.mono fun v hv => rgt_slice_snd hv
      exact hev.mono fun v hv =>
        (congrFun (hJC.2.1.1 fun c => (hv c).differentiableAt.hasDerivAt).deriv a).symm
    have hdA : AnalyticAt ℂ (fun p : ℂ × ℂ => R.lift.density p.1 (R.lift.rayPoint p.1 i z p.2)) (0, s) := by
      rw [hCan.2.2.2.2.1]
      exact AnalyticAt.comp (g := fun u : ℂ × MPt => d u.1 u.2) (f := fun p : ℂ × ℂ => (p.1, R.lift.rayPoint p.1 i z p.2))
        (hDen _ (hJC.2.2.2.2.2.2.2.2.1 C d B R hGraph hCan hz hs).2).1
        (analyticAt_fst.prod (AnalyticAt.pi hxA))
    fin_cases l
    · exact analyticAt_const
    · exact (hdA.pow 2).fun_mul (hxdA (0, 0))
    · exact (hdA.pow 2).fun_mul (hxdA (0, 1))
    · exact (hdA.pow 2).fun_mul (hxdA (1, 0))
    · exact (hdA.pow 2).fun_mul (hxdA (1, 1))
    · exact analyticAt_const
  have hwY_A : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ l : Fin 6, AnalyticAt ℂ (fun p : ℂ × ℂ => wY p.1 p.2 l) (0, s) :=
    fun s hs l => analyticAt_const.fun_sub ((hαA s hs).fun_mul (hkA s hs l))
  -- Check `wY' + trConn(wY) ≡ 0 (mod ε^(N+2))`
  have hwY_ode : ∀ s ∈ ball (0 : ℂ) ρ₀, ∀ l : Fin 6,
      jetTrunc (N + 1) (fun ε => deriv (fun u => wY ε u l) s +
        trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
          (deriv (R.lift.rayPoint ε i z) s) (wY ε s) l) = 0 := by
    intro s hs l
    have htrX : ∀ ε, trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
        (deriv (R.lift.rayPoint ε i z) s) trX = trTheta (deriv (R.lift.rayPoint ε i z) s) := fun ε => by
      have h1 := C_4_2_tractor_const_data.1 0 1 0
      unfold trConn trX trTheta
      rw [h1.1, h1.2.1, h1.2.2]
      have hmp : metricPair (R.lift.rawMetric ε (R.lift.rayPoint ε i z s)) (deriv (R.lift.rayPoint ε i z) s) 0 = 0 := by
        simp [metricPair]
      have hch : christoffelAction (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s) (deriv (R.lift.rayPoint ε i z) s) 0 = 0 := by
        funext m; simp [christoffelAction]
      rw [hmp, hch]; simp
    have hlin : ∀ ε, trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
        (deriv (R.lift.rayPoint ε i z) s) (wY ε s) l =
        trTheta (deriv (R.lift.rayPoint ε i z) s) l -
        α ε s * trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
          (deriv (R.lift.rayPoint ε i z) s) (trTheta (k_phys ε s)) l := fun ε => by
      dsimp only [wY]
      have h1 := (C_4_2_tractor_linear.2.2.2.1 (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
        (deriv (R.lift.rayPoint ε i z) s) 0 trX (-(α ε s) • trTheta (k_phys ε s)) (-(α ε s))).1
      have h2 := (C_4_2_tractor_linear.2.2.2.1 (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
        (deriv (R.lift.rayPoint ε i z) s) 0 (trTheta (k_phys ε s)) 0 (-(α ε s))).2.1
      rw [show trX - α ε s • trTheta (k_phys ε s) = trX + (-(α ε s)) • trTheta (k_phys ε s) by
        rw [neg_smul, sub_eq_add_neg], h1, h2, htrX]
      simp [sub_eq_add_neg]
    have hev : (fun ε => deriv (fun u => wY ε u l) s +
          trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
            (deriv (R.lift.rayPoint ε i z) s) (wY ε s) l) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => (trTheta (deriv (R.lift.rayPoint ε i z) s) l -
            deriv (α ε) s * trTheta (k_phys ε s) l) -
          α ε s * (deriv (fun u => trTheta (k_phys ε u) l) s +
            trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
              (deriv (R.lift.rayPoint ε i z) s) (trTheta (k_phys ε s)) l) := by
      have h1 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
        (hαA s hs).eventually_analyticAt
      have h2 := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => s) 0)).eventually
        (hkA s hs l).eventually_analyticAt
      filter_upwards [h1, h2] with ε h1ε h2ε
      have hd_prod : HasDerivAt (fun u => α ε u * trTheta (k_phys ε u) l)
          (deriv (α ε) s * trTheta (k_phys ε s) l + α ε s * deriv (fun u => trTheta (k_phys ε u) l) s) s :=
        (rgt_slice_snd h1ε).differentiableAt.hasDerivAt.mul (rgt_slice_snd h2ε).differentiableAt.hasDerivAt
      have hd_wY : HasDerivAt (fun u => wY ε u l)
          (-(deriv (α ε) s * trTheta (k_phys ε s) l + α ε s * deriv (fun u => trTheta (k_phys ε u) l) s)) s :=
        hd_prod.const_sub (trX l)
      rw [hd_wY.deriv, hlin ε]; ring
    have hθxd_A : AnalyticAt ℂ (fun ε => trTheta (deriv (R.lift.rayPoint ε i z) s) l) 0 := by
      have hxA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 a) (0, s) := fun a =>
        (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz) s (by rw [hCan.2.2.1]; exact hs)).1 a
      have hxdA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => deriv (R.lift.rayPoint v.1 i z) v.2 a) (0, s) := fun a => by
        refine (hJC.2.1.2.1 (hxA a)).congr ?_
        have hev' : ∀ᶠ v : ℂ × ℂ in 𝓝 (0, s), ∀ c : Index, AnalyticAt ℂ (fun u => R.lift.rayPoint v.1 i z u c) v.2 := by
          rw [Filter.eventually_all]; intro c
          exact (hxA c).eventually_analyticAt.mono fun v hv => rgt_slice_snd hv
        exact hev'.mono fun v hv =>
          (congrFun (hJC.2.1.1 fun c => (hv c).differentiableAt.hasDerivAt).deriv a).symm
      fin_cases l
      · exact analyticAt_const
      · exact rgt_slice_eps (hxdA (0, 0))
      · exact rgt_slice_eps (hxdA (0, 1))
      · exact rgt_slice_eps (hxdA (1, 0))
      · exact rgt_slice_eps (hxdA (1, 1))
      · exact analyticAt_const
    have hα'_A : AnalyticAt ℂ (fun ε => deriv (α ε) s) 0 := rgt_slice_eps (hJC.2.1.2.1 (hαA s hs))
    have hterm1 : jetTrunc (N + 1) (fun ε => trTheta (deriv (R.lift.rayPoint ε i z) s) l -
        deriv (α ε) s * trTheta (k_phys ε s) l) = 0 := by
      have hα_der : jetTrunc (N + 1) (fun ε => deriv (α ε) s) =
          jetTrunc (N + 1) (fun ε => (sourceRayDensity R.lift ε i z s)⁻¹ ^ 2) := (hEv s hs).2.2.2.2
      have hσs_A : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z s) 0 := rgt_slice_eps (hEv s hs).1
      have hσs_ne : sourceRayDensity R.lift 0 i z s ≠ 0 := (hEv s hs).2.1
      have hσs2_A : AnalyticAt ℂ (fun ε => sourceRayDensity R.lift ε i z s ^ 2) 0 := hσs_A.pow 2
      have hσsi2_A : AnalyticAt ℂ (fun ε => (sourceRayDensity R.lift ε i z s)⁻¹ ^ 2) 0 :=
        (hσs_A.fun_inv hσs_ne).pow 2
      have hθk_eq : ∀ ε, trTheta (k_phys ε s) l =
          sourceRayDensity R.lift ε i z s ^ 2 * trTheta (deriv (R.lift.rayPoint ε i z) s) l := fun ε => by
        dsimp only [k_phys, sourceRayDensity]
        fin_cases l <;> simp [trTheta, trVec, trUnIdx]
      rw [hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) hθxd_A (hα'_A.fun_mul (rgt_slice_eps (hkA s hs l))),
        hJC.1.2.2.2.2.2.2.1 (N + 1) hα'_A (rgt_slice_eps (hkA s hs l)), hα_der]
      simp_rw [hθk_eq]
      rw [hJC.1.2.2.2.2.2.2.1 (N + 1) hσs2_A hθxd_A, ← mul_assoc,
        ← hJC.1.2.2.2.2.2.2.1 (N + 1) hσsi2_A hσs2_A]
      have hcancel : (fun ε => (sourceRayDensity R.lift ε i z s)⁻¹ ^ 2 * sourceRayDensity R.lift ε i z s ^ 2) =ᶠ[𝓝 (0 : ℂ)]
          fun _ => (1 : ℂ) :=
        (hσs_A.continuousAt.eventually_ne hσs_ne).mono fun ε hε => by
          dsimp only at hε ⊢
          rw [← mul_pow, inv_mul_cancel₀ hε, one_pow]
      rw [hJC.1.2.1 (N + 1) hcancel, hJC.1.2.2.2.2.1 (N + 1), one_mul, sub_self]
    have hode_A : AnalyticAt ℂ (fun ε => deriv (fun u => trTheta (k_phys ε u) l) s +
        trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
          (deriv (R.lift.rayPoint ε i z) s) (trTheta (k_phys ε s)) l) 0 := by
      have htr_pt : ∀ ε, trConn (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
          (deriv (R.lift.rayPoint ε i z) s) (trTheta (k_phys ε s)) l =
          ∑ b : Fin 6, trConnMat (ε * Λ) (R.lift.rawMetric ε) (R.lift.rayPoint ε i z s)
            (deriv (R.lift.rayPoint ε i z) s) l b * trTheta (k_phys ε s) b :=
        fun ε => congrFun (trConnMat_mulVec _ _ _ _ _).symm l
      simp_rw [htr_pt]
      exact (rgt_slice_eps (hJC.2.1.2.1 (hkA s hs l))).fun_add
        (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (rgt_slice_eps (rgt_trConnMat_analyticAt Λ C d B R hGraph hDen hCan hz hs l b)).fun_mul
            (rgt_slice_eps (hkA s hs b)))
    rw [hJC.1.2.1 (N + 1) hev,
      hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) (hθxd_A.fun_sub (hα'_A.fun_mul (rgt_slice_eps (hkA s hs l))))
        ((rgt_slice_eps (hαA s hs)).fun_mul hode_A),
      hterm1, hJC.1.2.2.2.2.2.2.1 (N + 1) (rgt_slice_eps (hαA s hs)) hode_A,
      strict_phys_velocity_parallel_ode Λ C d B R hGraph hDen hCan hz hs l, mul_zero, sub_self]
  -- Apply `strict_transport_jet_unique` to `wY`!
  have hU_wY := strict_transport_jet_unique hρ₀ Λ R i z U Uinv hUA hUinvA hUinv0 hUinv_prop
    wY hwY_A hwY_ode
    (fun s hs l k => rgt_trConnMat_analyticAt Λ C d B R hGraph hDen hCan hz hs l k) ht q
  -- Since `α ε 0 = 0` for small `ε`, `wY ε 0 = trX` for small `ε`, so `U · trX ≡ trX - α(t) • trTheta(k_phys t)`
  have hα0_ev : (fun ε => α ε 0) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i z hz).mono fun ε ⟨_, _, hinit, _⟩ => by
      have hinit' : R.lift.fundamental ε i 0 z = 1 := hinit
      dsimp only [α, sourceReadoutAffineOffset, generationAffineDisplacement]
      change R.lift.fundamental ε i 0 z 0 1 / _ = 0
      rw [hinit']; simp
  have hU_trX : jetTrunc (N + 1) (fun ε => ((U ε t).mulVec trX) q) =
      jetTrunc (N + 1) (fun ε => trX q - α ε t * trTheta (k_phys ε t) q) := by
    have hev0 : (fun ε => ((U ε t).mulVec (wY ε 0)) q) =ᶠ[𝓝 (0 : ℂ)] fun ε => ((U ε t).mulVec trX) q :=
      hα0_ev.mono fun ε hε => by dsimp only [wY] at hε ⊢; rw [hε, zero_smul, sub_zero]
    exact (hJC.1.2.1 (N + 1) hev0).symm.trans hU_wY
  -- Add `α ε t * (U ε t · trTheta (k_phys 0)) ≡ α ε t * trTheta (k_phys t)`!
  have hU_trX_A : AnalyticAt ℂ (fun ε => ((U ε t).mulVec trX) q) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ => (rgt_slice_eps (hUA t ht q a)).fun_mul analyticAt_const
  have hU_k0_A : AnalyticAt ℂ (fun ε => ((U ε t).mulVec (trTheta (k_phys ε 0))) q) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (rgt_slice_eps (hUA t ht q a)).fun_mul (rgt_slice_eps (hkA 0 (mem_ball_self hρ₀) a))
  have hlin_sum : (fun ε => ((U ε t).mulVec (trX + α ε t • trTheta (k_phys ε 0))) q) =
      fun ε => ((U ε t).mulVec trX) q + α ε t * ((U ε t).mulVec (trTheta (k_phys ε 0))) q :=
    funext fun ε => by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
  have htrX_A : AnalyticAt ℂ (fun _ : ℂ => trX q) 0 := analyticAt_const
  rw [hlin_sum,
    hJC.1.2.2.2.2.2.1 (N + 1) hU_trX_A ((rgt_slice_eps (hαA t ht)).fun_mul hU_k0_A),
    hU_trX, hJC.1.2.2.2.2.2.2.1 (N + 1) (rgt_slice_eps (hαA t ht)) hU_k0_A,
    strict_transport_trTheta_phys Λ C d B R hGraph hDen hCan hz hUA hUinvA hUinv0 hUinv_prop ht q,
    hJC.1.2.2.2.2.2.2.2.2.1 (N + 1) htrX_A ((rgt_slice_eps (hαA t ht)).fun_mul (rgt_slice_eps (hkA t ht q))),
    hJC.1.2.2.2.2.2.2.1 (N + 1) (rgt_slice_eps (hαA t ht)) (rgt_slice_eps (hkA t ht q))]
  ring



@[expose] public section

theorem S_5_4_strict_ray_tractor_transport_v1_v1
    (h_1 : T_4_2_tractor_const_data)
    (h_2 : T_4_2_tractor_linear)
    (h_3 : T_4_tractor_form_parallel)
    (h_4 : T_holo_linear_ode_star)
    (h_5 : T_holo_osgood)
    (h_6 : T_5_ft14_step_jet_calculus_v1)
    (h_7 : T_5_ft14_step_optical_ode_v1) :
    T_5_4_strict_ray_tractor_transport_v1 := by
  have : RayTransHyp T_4_2_tractor_const_data := ⟨h_1⟩
  have : RayTransHyp T_4_2_tractor_linear := ⟨h_2⟩
  have : RayTransHyp T_4_tractor_form_parallel := ⟨h_3⟩
  have : RayTransHyp T_holo_linear_ode_star := ⟨h_4⟩
  have : RayTransHyp T_holo_osgood := ⟨h_5⟩
  have : RayTransHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_6⟩
  have : RayTransHyp T_5_ft14_step_optical_ode_v1 := ⟨h_7⟩
  exact ⟨strict_ray_null_and_geodesic,
    strict_exists_ray_tractor_transport,
    strict_transport_jet_unique,
    strict_transport_preserves_form,
    strict_transport_preserves_trI,
    strict_transport_trTheta_phys,
    strict_transport_position_eq_trX⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
