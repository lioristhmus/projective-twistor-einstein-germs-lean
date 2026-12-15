module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_1_normal_spin_transport_and_defect_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_point_pencil_and_affine_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_spin_local_twistor_algebra_and_lorentz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_projective_infinity_tractor_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_direct_fixed_rooted_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_root_chart_selected_counit_v1

/-!
# Solution Card for Helper Theorem J.6a (`S_j_6a_curved_lt_bundle_and_beta_v1_v1`)

Strictly 1 public declaration (`theorem S_j_6a_curved_lt_bundle_and_beta_v1_v1`), zero
`S_extra_defs`, zero `C_*`/`S_*`/direct-`D_*` imports, complete proof with zero warnings, zero
division by `Λ`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Private Helpers for Curved Local-Twistor Bundle, Output Diagram, and `β_O` -/

private theorem j6_hit_geo {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    IsGeodesicFlowOn g R K T γ := h.2.2.2.2.2.2.1

private theorem j6_hit_kbound {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
      ‖(F y).mulVec (nullDir d z)‖ < K := h.2.2.2.2.2.2.2.1

private theorem j6_hit_stay {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T → ‖γ x k t‖ < ρ₀ :=
  h.2.2.2.2.2.2.2.2.1

private theorem j6_hit_uniq {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (p : Index) (x k : Point), ‖x‖ < R → ‖k‖ < K → 1 / 50 < ‖k p‖ →
      ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T → γ x k t p = γ x k t' p → t = t' :=
  h.2.2.2.2.2.2.2.2.2.2.2.2

private theorem j6_adj2_smul (a : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    i3Adjugate2 (a • M) = a • i3Adjugate2 M := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (mul_neg _ _).symm

private theorem j6_block4_smul (a : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    i3Block4 (a • A) (a • B) (a • C) (a • D) = a • i3Block4 A B C D := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j6_block4_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    i3Block4 A₁ B₁ C₁ D₁ + i3Block4 A₂ B₂ C₂ D₂ =
      i3Block4 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j6_analyticAt_block4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B C D : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hA : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => A p a b) x)
    (hB : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => B p a b) x)
    (hC : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => C p a b) x)
    (hD : ∀ a b : Fin 2, AnalyticAt ℂ (fun p => D p a b) x)
    (i j : Fin 4) : AnalyticAt ℂ (fun p => i3Block4 (A p) (B p) (C p) (D p) i j) x := by
  fin_cases i <;> fin_cases j <;> dsimp [i3Block4] <;>
    first | exact hA _ _ | exact hB _ _ | exact hC _ _ | exact hD _ _

private theorem j6_pullback_eq_of_eq_id {F : Point → Point} {g : MetricField}
    (hF : F =ᶠ[𝓝 (0 : Point)] id) :
    ActualNonlinearMetricPullback.pullback F g =ᶠ[𝓝 (0 : Point)] g := by
  have hEv : ∀ᶠ x in 𝓝 (0 : Point), F =ᶠ[𝓝 x] id := hF.eventually_nhds
  filter_upwards [hF, hEv] with x hFx hFnx
  have hfd : fderiv ℂ F x = ContinuousLinearMap.id ℂ Point := by
    rw [hFnx.fderiv_eq]
    exact fderiv_fun_id
  have hJ : ActualNonlinearMetricPullback.jacobian F x = 1 := by
    ext a b
    change fderiv ℂ F x (Pi.single b (1 : ℂ)) a = (1 : Matrix Index Index ℂ) a b
    rw [hfd]
    simp [Matrix.one_apply, Pi.single_apply]
  simp [ActualNonlinearMetricPullback.pullback, hJ, hFx]

private theorem j6_metric_germ_eq_of_fixed_mark_id {F : Point → Point} {g₁ g₂ : MetricField}
    (hIso : IsFixedMarkIsometryVia F g₁ g₂) (hFid : F =ᶠ[𝓝 (0 : Point)] id) :
    g₁ =ᶠ[𝓝 (0 : Point)] g₂ :=
  hIso.2.2.2.symm.trans (j6_pullback_eq_of_eq_id hFid)

private theorem j6_calibratedAffineRecovers_congr {ι : Type} {C : CalibratedAffineTuple ι}
    {g₁ g₂ : MetricField} (hrec : CalibratedAffineRecovers C g₁) (heq : g₁ =ᶠ[𝓝 (0 : Point)] g₂) :
    CalibratedAffineRecovers C g₂ := by
  refine ⟨fun p q => (hrec.1 p q).congr (heq.mono fun x hx => by simp [hx]), ?_⟩
  filter_upwards [hrec.2, heq] with x hx hgx
  simpa [hgx] using hx

private theorem j6_comp_id_germ {f g : MPt → MPt}
    (hf : f =ᶠ[𝓝 (0 : MPt)] id) (hg : g =ᶠ[𝓝 (0 : MPt)] id) :
    (g ∘ f) =ᶠ[𝓝 (0 : MPt)] id := by
  have hf0 : f 0 = 0 := hf.self_of_nhds
  have hf_cont : ContinuousAt f 0 := continuousAt_id.congr hf.symm
  have hgf : ∀ᶠ x in 𝓝 (0 : MPt), g (f x) = f x :=
    hf_cont.eventually (by rw [hf0]; exact hg)
  filter_upwards [hf, hgf] with x hfx hgfx
  show g (f x) = x
  rw [hgfx]
  exact hfx

private theorem j6_comp_id_germ_fun {f g : MPt → MPt}
    (hf : f =ᶠ[𝓝 (0 : MPt)] id) (hg : g =ᶠ[𝓝 (0 : MPt)] id) :
    (fun x => g (f x)) =ᶠ[𝓝 (0 : MPt)] id :=
  j6_comp_id_germ hf hg

private theorem j6_coordPartial_congr {f₁ f₂ : Point → ℂ} {x : Point}
    (he : f₁ =ᶠ[𝓝 x] f₂) (a : Index) : coordPartial a f₁ x = coordPartial a f₂ x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem j6_connection_congr {g₁ g₂ : MetricField} {x : Point}
    (hg : g₁ =ᶠ[𝓝 x] g₂) (b c m : Index) :
    connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x b c m =
    connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) x b c m := by
  have hmf : metricFirst g₁ x = metricFirst g₂ x := by
    funext i p q
    exact j6_coordPartial_congr (hg.mono fun y hy => congrFun (congrFun hy p) q) i
  simp only [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse,
    hg.self_of_nhds, hmf]

private theorem j6_ricci_congr {g₁ g₂ : MetricField} {x : Point}
    (hg : g₁ =ᶠ[𝓝 x] g₂) (b c : Index) :
    WaveMetricGeometry.ricci g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x b c =
    WaveMetricGeometry.ricci g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) x b c := by
  have hconn : ∀ a d m,
      (fun y => connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y a d m) =ᶠ[𝓝 x]
      (fun y => connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) y a d m) :=
    fun a d m => hg.eventually_nhds.mono fun y hy => j6_connection_congr hy a d m
  have hrc : ∀ a d e m,
      raisedCurvature g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x a d e m =
      raisedCurvature g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) x a d e m := by
    intro a d e m
    simp only [raisedCurvature]
    rw [j6_coordPartial_congr (hconn d e m) a, j6_coordPartial_congr (hconn a e m) d]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [j6_connection_congr hg a n m, j6_connection_congr hg d e n,
      j6_connection_congr hg d n m, j6_connection_congr hg a e n]
  simp only [WaveMetricGeometry.ricci, curvature,
    ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, hg.self_of_nhds, hrc]

private theorem j6_normalSchouten_congr {g₁ g₂ : MetricField} {x : Point}
    (hg : g₁ =ᶠ[𝓝 x] g₂) :
    normalSchouten g₁ x = normalSchouten g₂ x := by
  ext b c
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten,
    WaveMetricGeometry.scalarCurvature, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse,
    hg.self_of_nhds, j6_ricci_congr hg]

private theorem j6_normalLaplacian_congr {g₁ g₂ : MetricField} {ω : Point → ℂ} {x : Point}
    (hg : g₁ =ᶠ[𝓝 x] g₂) :
    normalLaplacian g₁ ω x = normalLaplacian g₂ ω x := by
  unfold normalLaplacian normalCovariantDerivative
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgn : normalGradient g₁ ω =ᶠ[𝓝 x] normalGradient g₂ ω :=
    hg.mono fun y hy => by simp only [normalGradient, hy]
  have hchr : christoffelAction g₁ x (Pi.single i 1) (normalGradient g₁ ω x) =
      christoffelAction g₂ x (Pi.single i 1) (normalGradient g₂ ω x) := by
    funext m
    simp only [christoffelAction, hgn.self_of_nhds, j6_connection_congr hg]
  simp only [hgn.fderiv_eq, hchr]

private theorem j6_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) :
    AnalyticAt ℂ (fun y => (M y).det) x := by
  have hEq : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, M y (σ i) i := by
    ext y
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hM (σ i) i)

private theorem j6_analyticAt_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (i j : n) :
    AnalyticAt ℂ (fun y => (M y).adjugate i j) x := by
  have hEq : (fun y => (M y).adjugate i j) =
      fun y => ((M y).updateRow j (Pi.single i (1 : ℂ))).det := by
    ext y
    exact Matrix.adjugate_apply (M y) i j
  rw [hEq]
  refine j6_analyticAt_det fun a b => ?_
  by_cases ha : a = j
  · subst ha
    have : (fun y => (M y).updateRow a (Pi.single i (1 : ℂ)) a b) =
        fun _ : E => (Pi.single i (1 : ℂ) : n → ℂ) b := by
      ext y; simp [Matrix.updateRow_self]
    rw [this]
    exact analyticAt_const
  · have : (fun y => (M y).updateRow j (Pi.single i (1 : ℂ)) a b) = fun y => M y a b := by
      ext y; simp [Matrix.updateRow_ne ha]
    rw [this]
    exact hM a b

private theorem j6_analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : E → Matrix n n ℂ} {x : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hdet : (M x).det ≠ 0) (i j : n) :
    AnalyticAt ℂ (fun y => (M y)⁻¹ i j) x := by
  have hdetA : AnalyticAt ℂ (fun y => (M y).det) x := j6_analyticAt_det hM
  have hadjA : AnalyticAt ℂ (fun y => (M y).adjugate i j) x := j6_analyticAt_adjugate hM i j
  have hEv : (fun y => (M y)⁻¹ i j) =ᶠ[𝓝 x] fun y => ((M y).det)⁻¹ * (M y).adjugate i j := by
    filter_upwards [hdetA.continuousAt.eventually_ne hdet] with y _
    simp [Matrix.inv_def, Ring.inverse_eq_inv', smul_eq_mul]
  exact ((hdetA.inv hdet).mul hadjA).congr hEv.symm

private theorem j6_analyticAt_coordPartial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    AnalyticAt ℂ (coordPartial a f) x := by
  have hEv : coordPartial a f =ᶠ[𝓝 x] fun y => fderiv ℂ f y (Pi.single a (1 : ℂ)) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    have hsh : HasDerivAt (shift y a) (Pi.single a (1 : ℂ)) 0 := by
      have hpi : ContinuousLinearMap.toSpanSingleton ℂ (Pi.single a (1 : ℂ)) =
          ContinuousLinearMap.pi fun j =>
            ContinuousLinearMap.toSpanSingleton ℂ ((Pi.single a (1 : ℂ) : Point) j) := by
        ext t; simp
      rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
      intro j
      rw [← hasDerivAt_iff_hasFDerivAt]
      by_cases hj : j = a
      · subst hj
        have hEq : (fun t : ℂ => shift y j t j) = fun t => y j + t := by
          ext t; simp [shift]
        rw [hEq, Pi.single_eq_same]
        exact (hasDerivAt_id (0 : ℂ)).const_add (y j)
      · have hEq : (fun t : ℂ => shift y a t j) = fun _ => y j := by
          ext t; simp [shift, hj]
        rw [hEq, Pi.single_eq_of_ne hj]
        exact hasDerivAt_const (0 : ℂ) (y j)
    have hcomp : HasDerivAt (fun t : ℂ => f (shift y a t)) (fderiv ℂ f y (Pi.single a (1 : ℂ))) 0 := by
      have hf' : HasFDerivAt f (fderiv ℂ f y) (shift y a 0) := by
        simpa [shift_zero] using hy.differentiableAt.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 hsh
    exact hcomp.deriv
  have hclm : AnalyticAt ℂ (fun L : Point →L[ℂ] ℂ => L (Pi.single a (1 : ℂ))) (fderiv ℂ f x) :=
    (ContinuousLinearMap.apply ℂ ℂ (Pi.single a (1 : ℂ))).analyticAt (fderiv ℂ f x)
  exact (hclm.comp hf.fderiv).congr hEv.symm

private theorem j6_hasDerivAt_pi {ι : Type*} [Fintype ι] {f : ℂ → ι → ℂ} {d : ι → ℂ} {x : ℂ} :
    HasDerivAt f d x ↔ ∀ i, HasDerivAt (fun z => f z i) (d i) x :=
  hasFDerivAtFilter_pi'

private theorem j6_hasDerivAt_shift (x : Point) (a : Index) :
    HasDerivAt (shift x a) (Pi.single a (1 : ℂ)) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single a (1 : ℂ))).const_add x
  convert h using 1
  · ext t b; by_cases hba : b = a <;> simp [shift, hba]
  · simp

private theorem j6_const_of_hasDerivAt_zero {D : Set ℂ} {f : ℂ → ℂ} {s0 t : ℂ}
    (hconv : Convex ℝ D) (hs0 : s0 ∈ D) (ht : t ∈ D)
    (hd : ∀ u ∈ D, HasDerivAt f 0 u) :
    f t = f s0 := by
  let γ : ℝ → ℂ := fun u => (1 - u) • s0 + u • t
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ D := fun u hu =>
    hconv hs0 ht (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (t - s0) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => (1 - x) • s0) ((-1 : ℝ) • s0) u :=
      (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)).smul_const s0
    have h2 : HasDerivAt (fun x : ℝ => x • t) ((1 : ℝ) • t) u :=
      (hasDerivAt_id u).smul_const t
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) 0 u := by
    intro u hu
    simpa only [smul_zero] using (hd (γ u) (hγ_mem u hu)).scomp u (hγ_deriv u)
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (f := f ∘ γ)
    (fun u hu => (hcomp u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hfd := (hcomp u hu).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1)
      rw [hfd.fderivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ) u hu)]
      ext; simp)
    (Set.right_mem_Icc.2 zero_le_one)
    (Set.left_mem_Icc.2 zero_le_one)
  have h1 : γ 1 = t := by simp [γ]
  have h0 : γ 0 = s0 := by simp [γ]
  simpa only [Function.comp_apply, h1, h0] using hconst

private theorem j6_frame_det_ne_zero {M F : Matrix Index Index ℂ}
    (hGram : Fᵀ * M * F = FixedTangent.metric) : F.det ≠ 0 := by
  have hmet : FixedTangent.metric.det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  intro h0
  have hd := congrArg Matrix.det hGram
  rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hd
  exact hmet hd.symm

private theorem j6_frameConn_smul (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (y v : Point) (a : ℂ) :
    j6FrameConn g F y (a • v) = a • j6FrameConn g F y v := by
  unfold j6FrameConn
  dsimp only
  have hM : Matrix.of (fun m i =>
      (∑ b : Index, (a • v) b * coordPartial b (fun z => F z m i) y) +
      ∑ b : Index, ∑ n : Index,
        connection (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
            (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))) y b n m *
          (a • v) b * F y n i) =
      a • Matrix.of (fun m i =>
        (∑ b : Index, v b * coordPartial b (fun z => F z m i) y) +
        ∑ b : Index, ∑ n : Index,
          connection (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
              (fun z => (1 / 2 : ℂ) • (g z + (g z).transpose))) y b n m *
            v b * F y n i) := by
    ext m i
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, mul_add,
      Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n _ => by ring
  rw [hM, Matrix.mul_smul]

private theorem j6_einsteinLTConn_smul (Λ : ℂ) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (y v : Point) (a : ℂ) :
    j6EinsteinLTConn Λ g F y (a • v) = a • j6EinsteinLTConn Λ g F y v := by
  unfold j6EinsteinLTConn i3FullLTConn i3DiagSpinConn i3SpinConnBlock i3SpinConnBlockOver
  dsimp only
  rw [j6_frameConn_smul]
  have hU : SpinConnectionAlgebra.alpha (a • j6FrameConn g F y v) =
      a • SpinConnectionAlgebra.alpha (j6FrameConn g F y v) := by
    ext p q
    simp [SpinConnectionAlgebra.alpha]
    ring
  have hV : SpinConnectionAlgebra.beta (a • j6FrameConn g F y v) =
      a • SpinConnectionAlgebra.beta (j6FrameConn g F y v) := by
    ext p q
    simp [SpinConnectionAlgebra.beta]
    ring
  have hθ : i3SolderMat ((F y)⁻¹.mulVec (a • v)) = a • i3SolderMat ((F y)⁻¹.mulVec v) := by
    rw [Matrix.mulVec_smul]
    ext p q
    simp [i3SolderMat, Pi.smul_apply, smul_eq_mul]
  rw [hU, hV, hθ, Matrix.transpose_smul, ← smul_neg, j6_adj2_smul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [smul_comm Complex.I a, smul_comm (Complex.I * (Λ / 6)) a, smul_add,
    ← j6_block4_smul, ← j6_block4_smul]
  simp only [smul_zero]

private theorem j6_frameConn_eta_skew
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {Λ : ℂ} {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ} {y : Point}
    (hy : ‖y‖ < ρ)
    (hgReg : ∀ z : Point, ‖z‖ < ρ →
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) z) ∧
      (∀ a b, g z a b = g z b a) ∧ (g z).det ≠ 0)
    (hRad : IsRadialFrameOn g ρ F)
    (v : Point) :
    let ω := j6FrameConn g F y v
    SpinConnectionAlgebra.EtaSkew ω ∧
    SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.alpha ω) ∧
    SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.beta ω) ∧
    ω = SpinConnectionAlgebra.tensorSum
      (SpinConnectionAlgebra.alpha ω) (SpinConnectionAlgebra.beta ω) ∧
    (j6EinsteinLTConn Λ g F y v).trace = 0 := by
  let gS : MetricField := fun z => (1 / 2 : ℂ) • (g z + (g z).transpose)
  let inv := ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS
  have hyBall : y ∈ Metric.ball (0 : Point) ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hgS_eq : ∀ z ∈ Metric.ball (0 : Point) ρ, gS z = g z := by
    intro z hz
    have hz' : ‖z‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    ext a b; simp [gS, (hgReg z hz').2.1 a b]; ring
  have hgS_sym : ∀ z b d, gS z b d = gS z d b := fun z b d => by simp [gS, add_comm]
  have hgS_an : ∀ b d, AnalyticAt ℂ (fun z => gS z b d) y := fun b d =>
    analyticAt_const.mul (((hgReg y hy).1 b d).add ((hgReg y hy).1 d b))
  have hgS_inv : gS y * inv y = 1 := by
    have hu : IsUnit (gS y).det := isUnit_iff_ne_zero.mpr (by rw [hgS_eq y hyBall]; exact (hgReg y hy).2.2)
    exact Matrix.mul_nonsing_inv (gS y) hu
  have hGram_y : (F y)ᵀ * gS y * F y = FixedTangent.metric := by
    rw [hgS_eq y hyBall]; exact (hRad.2 y hyBall).2.1
  have hFdet : (F y).det ≠ 0 := j6_frame_det_ne_zero hGram_y
  have hF_mul : F y * (F y)⁻¹ = 1 := Matrix.mul_nonsing_inv (F y) (isUnit_iff_ne_zero.mpr hFdet)
  have hF_pair : ∀ u w : Point,
      MetricFrameOperations.pair (gS y) ((F y).mulVec u) ((F y).mulVec w) =
        MetricFrameOperations.pair FixedTangent.metric u w := by
    intro u w
    have hEq1 : ∀ M : Matrix Index Index ℂ, ∀ p q : Point,
        MetricFrameOperations.pair M p q = dotProduct p (M.mulVec q) := by
      intro M p q
      simp [MetricFrameOperations.pair, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [hEq1, hEq1, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hGram_y,
      Matrix.dotProduct_mulVec]
  -- Define per-direction frame connection ω_a and show EtaSkew ω_a
  let ωa : Index → Matrix Index Index ℂ := fun a =>
    (F y)⁻¹ * Matrix.of (fun m i =>
      coordPartial a (fun z => F z m i) y +
      ∑ n : Index, connection gS inv y a n m * F y n i)
  have hω_sum : j6FrameConn g F y v = ∑ a : Index, v a • ωa a := by
    ext p q
    simp only [j6FrameConn, ωa, gS, inv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun n _ => by ring
  have hEta_a : ∀ a : Index, SpinConnectionAlgebra.EtaSkew (ωa a) := by
    intro a i j
    have hm : ∀ b c, HasDerivAt (fun t => gS (shift y a t) b c) (metricFirst gS y a b c) 0 := by
      intro b c
      have hh : AnalyticAt ℂ (fun z => gS z b c) (shift y a 0) := by simpa [shift_zero] using hgS_an b c
      exact (hh.comp (FiniteWaveGeometry.analyticAt_shift y a)).differentiableAt.hasDerivAt
    have hdF : ∀ k b, HasDerivAt (fun t => F (shift y a t) b k)
        (coordPartial a (fun z => F z b k) y) 0 := by
      intro k b
      have hh : AnalyticAt ℂ (fun z => F z b k) (shift y a 0) := by
        simpa [shift_zero] using (hRad.2 y hyBall).1 b k
      exact (hh.comp (FiniteWaveGeometry.analyticAt_shift y a)).differentiableAt.hasDerivAt
    have hp := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
        ((hm b c).fun_mul (hdF i b)).fun_mul (hdF j c)))
    have ht : Tendsto (shift y a) (𝓝 0) (𝓝 y) := by
      simpa only [shift_zero] using ((continuous_shift y a).continuousAt (x := (0 : ℂ))).tendsto
    have he : (fun t => ∑ b : Index, ∑ c : Index,
        gS (shift y a t) b c * F (shift y a t) b i * F (shift y a t) c j) =ᶠ[𝓝 0]
        (fun _ => FixedTangent.metric i j) := by
      filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hyBall)] with t htB
      have hG : (F (shift y a t))ᵀ * gS (shift y a t) * F (shift y a t) = FixedTangent.metric := by
        rw [hgS_eq _ htB]; exact (hRad.2 _ htB).2.1
      have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) hG
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at hij
      rw [Finset.sum_comm] at hij
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hij
    have hz := (hp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const 0 (FixedTangent.metric i j))
    simp only [shift_zero] at hz
    have hdiff_gram :
        (∑ b : Index, ∑ c : Index, metricFirst gS y a b c * F y b i * F y c j) +
        MetricFrameOperations.pair (gS y) (fun b => coordPartial a (fun z => F z b i) y) (fun c => F y c j) +
        MetricFrameOperations.pair (gS y) (fun b => F y b i) (fun c => coordPartial a (fun z => F z c j) y) = 0 := by
      have h1 : (∑ b : Index, ∑ c : Index,
          ((metricFirst gS y a b c * F y b i + gS y b c * coordPartial a (fun z => F z b i) y) * F y c j +
            gS y b c * F y b i * coordPartial a (fun z => F z c j) y)) = 0 := hz
      simpa only [add_mul, mul_add, Finset.sum_add_distrib, MetricFrameOperations.pair, mul_assoc,
        mul_left_comm, mul_comm] using h1
    rw [MetricFrameConnection.metric_compatible_pair gS inv y hgS_inv hgS_sym a
      (fun b => F y b i) (fun c => F y c j)] at hdiff_gram
    let covF : Index → Point := fun k m =>
      coordPartial a (fun z => F z m k) y + ∑ n : Index, connection gS inv y a n m * F y n k
    have hcov_pair :
        MetricFrameOperations.pair (gS y) (covF i) (fun c => F y c j) +
        MetricFrameOperations.pair (gS y) (fun b => F y b i) (covF j) = 0 := by
      have hL : MetricFrameOperations.pair (gS y) (covF i) (fun c => F y c j) =
          MetricFrameOperations.pair (gS y) (fun b => coordPartial a (fun z => F z b i) y) (fun c => F y c j) +
          MetricFrameOperations.pair (gS y) (MetricFrameConnection.connectionVector gS inv y a (fun b => F y b i))
            (fun c => F y c j) := by
        simp [covF, MetricFrameOperations.pair, MetricFrameConnection.connectionVector,
          add_mul, mul_add, Finset.sum_add_distrib]
      have hR : MetricFrameOperations.pair (gS y) (fun b => F y b i) (covF j) =
          MetricFrameOperations.pair (gS y) (fun b => F y b i) (fun c => coordPartial a (fun z => F z c j) y) +
          MetricFrameOperations.pair (gS y) (fun b => F y b i)
            (MetricFrameConnection.connectionVector gS inv y a (fun c => F y c j)) := by
        simp [covF, MetricFrameOperations.pair, MetricFrameConnection.connectionVector,
          mul_add, Finset.sum_add_distrib]
      rw [hL, hR]; linear_combination hdiff_gram
    have hcov_col : ∀ k, (F y).mulVec (fun r => ωa a r k) = covF k := by
      intro k
      have hcol : (F y * ωa a) = Matrix.of (fun m r => covF r m) := by
        simp only [ωa, ← Matrix.mul_assoc, hF_mul, Matrix.one_mul]; rfl
      funext m
      have hm := congrArg (fun M : Matrix Index Index ℂ => M m k) hcol
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hm
    have hF_col : ∀ k, (F y).mulVec (Pi.single k 1) = fun c => F y c k := by
      intro k; funext c; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hcov_col i, ← hF_col j, ← hF_col i, ← hcov_col j, hF_pair, hF_pair] at hcov_pair
    simpa [MetricFrameOperations.pair, Pi.single_apply, mul_comm] using hcov_pair
  have hEta : SpinConnectionAlgebra.EtaSkew (j6FrameConn g F y v) := by
    intro i j
    rw [hω_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    conv_lhs =>
      arg 1; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : (∑ k : Index, FixedTangent.metric k j * (v a * ωa a k i)) +
        (∑ k : Index, FixedTangent.metric i k * (v a * ωa a k j)) =
        v a * ((∑ k : Index, FixedTangent.metric k j * ωa a k i) +
          (∑ k : Index, FixedTangent.metric i k * ωa a k j)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hEta_a a i j, mul_zero]
  have hU : SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.alpha (j6FrameConn g F y v)) :=
    SpinConnectionAlgebra.trace_alpha _ hEta
  have hV : SpinConnectionAlgebra.TraceFree (SpinConnectionAlgebra.beta (j6FrameConn g F y v)) :=
    SpinConnectionAlgebra.trace_beta _ hEta
  exact ⟨hEta, hU, hV, SpinConnectionAlgebra.decomposition _ hEta,
    hj2.1.2.2.2.1 (Λ / 6) _ _ _ hU hV⟩

private theorem j6_frameConn_analyticAt
    {Λ : ℂ} {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ}
    (hEin : IsMarkedEinsteinGerm Λ g) (hρ : 0 < ρ) (hRad : IsRadialFrameOn g ρ F) :
    ∀ p q : Index, AnalyticAt ℂ (fun z : Point × Point => j6FrameConn g F z.1 z.2 p q) (0, 0) := by
  let gS : MetricField := fun z => (1 / 2 : ℂ) • (g z + (g z).transpose)
  let inv := ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS
  have hgS_an : ∀ a b, AnalyticAt ℂ (fun y => gS y a b) 0 := fun a b =>
    analyticAt_const.mul ((hEin.1 a b).add (hEin.1 b a))
  have hgS_0 : gS 0 = FixedTangent.metric := by
    ext a b
    have hs : FixedTangent.metric a b = FixedTangent.metric b a := FixedTangent.metric_symmetric a b
    simp [gS, hEin.2.2.1, hs]; ring
  have hDet0 : (gS 0).det ≠ 0 := by
    rw [hgS_0]
    exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  have hinv_an : ∀ a b, AnalyticAt ℂ (fun y => inv y a b) 0 := fun a b =>
    j6_analyticAt_inv hgS_an hDet0 a b
  have hF_an : ∀ a b, AnalyticAt ℂ (fun y => F y a b) 0 :=
    (hRad.2 0 (by simpa using hρ)).1
  have hF_det0 : (F 0).det ≠ 0 := by rw [hRad.1, Matrix.det_one]; exact one_ne_zero
  have hFinv_an : ∀ a b, AnalyticAt ℂ (fun y => (F y)⁻¹ a b) 0 := fun a b =>
    j6_analyticAt_inv hF_an hF_det0 a b
  have hconn_an : ∀ a b m, AnalyticAt ℂ (fun y => connection gS inv y a b m) 0 := by
    intro a b m
    unfold connection CoordinateCurvature.lowerConnection metricFirst
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum Finset.univ fun c _ => ?_
    refine (hinv_an m c).mul ?_
    exact (((j6_analyticAt_coordPartial (hgS_an b c) a).add
      (j6_analyticAt_coordPartial (hgS_an a c) b)).sub
      (j6_analyticAt_coordPartial (hgS_an a b) c)).div analyticAt_const (by norm_num)
  have hv_an : ∀ a : Index, AnalyticAt ℂ (fun z : Point × Point => z.2 a) (0, 0) := fun a =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
      (ContinuousLinearMap.snd ℂ Point Point)).analyticAt (0, 0)
  intro p q
  have hEq : (fun z : Point × Point => j6FrameConn g F z.1 z.2 p q) =
      fun z => ∑ m : Index, (F z.1)⁻¹ p m *
        ((∑ a : Index, z.2 a * coordPartial a (fun x => F x m q) z.1) +
         ∑ a : Index, ∑ n : Index, connection gS inv z.1 a n m * z.2 a * F z.1 n q) := by
    funext z; simp [j6FrameConn, gS, inv, Matrix.mul_apply]
  rw [hEq]
  have hfst : AnalyticAt ℂ (fun z : Point × Point => z.1) (0, 0) :=
    (ContinuousLinearMap.fst ℂ Point Point).analyticAt (0, 0)
  refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
  refine ((hFinv_an p m).comp_of_eq hfst rfl).mul ?_
  refine (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (hv_an a).mul ((j6_analyticAt_coordPartial (hF_an m q) a).comp_of_eq hfst rfl)).add ?_
  refine Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun n _ => ?_
  exact (((hconn_an a n m).comp_of_eq hfst rfl).mul
    (hv_an a)).mul ((hF_an n q).comp_of_eq hfst rfl)

private theorem j6_einsteinLTConn_analyticAt
    {Λ : ℂ} {g : MetricField} {F : Point → Matrix Index Index ℂ} {ρ : ℝ}
    (hEin : IsMarkedEinsteinGerm Λ g) (hρ : 0 < ρ) (hRad : IsRadialFrameOn g ρ F) :
    ∀ i j : Fin 4, AnalyticAt ℂ (fun p : Point × Point => j6EinsteinLTConn Λ g F p.1 p.2 i j) (0, 0) := by
  have hfc_an := j6_frameConn_analyticAt hEin hρ hRad
  have hF_an : ∀ a b, AnalyticAt ℂ (fun y => F y a b) 0 := (hRad.2 0 (by simpa using hρ)).1
  have hF_det0 : (F 0).det ≠ 0 := by rw [hRad.1, Matrix.det_one]; exact one_ne_zero
  have hFinv_an : ∀ a b, AnalyticAt ℂ (fun y => (F y)⁻¹ a b) 0 := fun a b =>
    j6_analyticAt_inv hF_an hF_det0 a b
  have hv_an : ∀ a : Index, AnalyticAt ℂ (fun z : Point × Point => z.2 a) (0, 0) := fun a =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
      (ContinuousLinearMap.snd ℂ Point Point)).analyticAt (0, 0)
  have hU_dir : ∀ p q, AnalyticAt ℂ (fun z : Point × Point =>
      SpinConnectionAlgebra.alpha (j6FrameConn g F z.1 z.2) p q) (0, 0) := fun p q =>
    analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc_an (p, r) (q, r))
  have hV_dir : ∀ p q, AnalyticAt ℂ (fun z : Point × Point =>
      SpinConnectionAlgebra.beta (j6FrameConn g F z.1 z.2) p q) (0, 0) := fun p q =>
    analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc_an (r, p) (r, q))
  have hθ_dir : ∀ p q, AnalyticAt ℂ (fun z : Point × Point =>
      i3SolderMat ((F z.1)⁻¹.mulVec z.2) p q) (0, 0) := by
    intro p q
    have hEq : (fun z : Point × Point => i3SolderMat ((F z.1)⁻¹.mulVec z.2) p q) =
        fun z => ∑ b : Index, (F z.1)⁻¹ (p, q) b * z.2 b := by
      ext z; simp [i3SolderMat, Matrix.mulVec, dotProduct]
    rw [hEq]
    refine Finset.analyticAt_fun_sum Finset.univ fun b _ => ?_
    exact ((hFinv_an (p, q) b).comp (f := fun z : Point × Point => z.1) analyticAt_fst).mul (hv_an b)
  have hI_an : AnalyticAt ℂ (fun _ : Point × Point => Complex.I) (0, 0) := analyticAt_const
  have hIL_an : AnalyticAt ℂ (fun _ : Point × Point => Complex.I * (Λ / 6)) (0, 0) := analyticAt_const
  have hAdj_an : ∀ p q : Fin 2, AnalyticAt ℂ (fun z : Point × Point =>
      (Complex.I • ((Λ / 6) • i3Adjugate2 (i3SolderMat ((F z.1)⁻¹.mulVec z.2)))) p q) (0, 0) := by
    intro p q
    have hEq : (fun z : Point × Point =>
        (Complex.I • ((Λ / 6) • i3Adjugate2 (i3SolderMat ((F z.1)⁻¹.mulVec z.2)))) p q) =
        fun z => (Complex.I * (Λ / 6)) * i3Adjugate2 (i3SolderMat ((F z.1)⁻¹.mulVec z.2)) p q := by
      funext z; simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [hEq]
    refine hIL_an.mul ?_
    fin_cases p <;> fin_cases q <;>
      dsimp only [i3Adjugate2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hθ_dir 1 1
    · exact (hθ_dir 0 1).neg
    · exact (hθ_dir 1 0).neg
    · exact hθ_dir 0 0
  have hEqFull : (fun z : Point × Point => j6EinsteinLTConn Λ g F z.1 z.2) =
      fun z => i3Block4
        (SpinConnectionAlgebra.alpha (j6FrameConn g F z.1 z.2))
        (Complex.I • i3SolderMat ((F z.1)⁻¹.mulVec z.2))
        (Complex.I • ((Λ / 6) • i3Adjugate2 (i3SolderMat ((F z.1)⁻¹.mulVec z.2))))
        (-(SpinConnectionAlgebra.beta (j6FrameConn g F z.1 z.2)).transpose) := by
    funext z
    unfold j6EinsteinLTConn i3FullLTConn i3DiagSpinConn i3SpinConnBlock i3SpinConnBlockOver
    rw [j6_block4_add, add_zero, zero_add, zero_add, add_zero]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_smul]
  intro i j
  rw [show (fun p : Point × Point => j6EinsteinLTConn Λ g F p.1 p.2 i j) =
      fun p => i3Block4
        (SpinConnectionAlgebra.alpha (j6FrameConn g F p.1 p.2))
        (Complex.I • i3SolderMat ((F p.1)⁻¹.mulVec p.2))
        (Complex.I • ((Λ / 6) • i3Adjugate2 (i3SolderMat ((F p.1)⁻¹.mulVec p.2))))
        (-(SpinConnectionAlgebra.beta (j6FrameConn g F p.1 p.2)).transpose) i j by
    funext p; exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) (congrFun hEqFull p)]
  exact j6_analyticAt_block4 hU_dir (fun p q => hI_an.mul (hθ_dir p q)) hAdj_an
    (fun p q => (hV_dir q p).neg) i j

private theorem j6_nullDir_nonzero_null (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z ≠ 0 ∧
    metricPair FixedTangent.metric (nullDir (a, b) z) (nullDir (a, b) z) = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := congrFun h (p1Hat a, p1Hat b)
    simp [nullDir, p1Spinor] at h1
  · unfold metricPair FixedTangent.metric nullDir
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.epsilonLower]
    ring

private theorem j6_diffAt_atlasCoord_Q {ι : Type} (C : CalibratedAffineTuple ι)
    (hAt : IsHoloAtlas 5 C.U C.O C.phi)
    {W_hol : Set MPt} (ab1 ab2 : Bool)
    (hQhol : IsAtlasHolOn C.O C.phi (W_hol ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => C.Q y.1 ab1 ab2 y.2))
    {x : MPt} (hx : x ∈ W_hol) (z : ℂ × ℂ) (i : ι)
    (hin : AtlasInChart C.O (C.Q x ab1 ab2 z) i) :
    DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) := by
  obtain ⟨j, hIn_j_ev, hDiff_j⟩ := hQhol (x, z) ⟨hx, Set.mem_univ z⟩
  have hIn_j0 : AtlasInChart C.O (C.Q x ab1 ab2 z) j := hIn_j_ev.self_of_nhds
  have hj_to_i : atlasCoord C.phi (C.Q x ab1 ab2 z) j ∈ C.O j i := by
    have hmap : C.phi (C.Q x ab1 ab2 z).1 j (C.Q x ab1 ab2 z).2 ∈ C.O j (C.Q x ab1 ab2 z).1 :=
      hAt.2.2.2.2.1 _ _ hIn_j0
    have hback : C.phi j (C.Q x ab1 ab2 z).1 (C.phi (C.Q x ab1 ab2 z).1 j (C.Q x ab1 ab2 z).2) =
        (C.Q x ab1 ab2 z).2 := hAt.2.2.2.2.2.1 _ _ _ hIn_j0
    exact (hAt.2.2.2.2.2.2.1 j (C.Q x ab1 ab2 z).1 i _ hmap (by rwa [hback])).1
  have hmem_Oji_ev : ∀ᶠ y in 𝓝 (x, z), atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j ∈ C.O j i :=
    hDiff_j.continuousAt.preimage_mem_nhds ((hAt.2.1 j i).1.mem_nhds hj_to_i)
  have heq_ev : (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) =ᶠ[𝓝 (x, z)]
      fun y => C.phi j i (atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) j) := by
    filter_upwards [hIn_j_ev, hmem_Oji_ev] with y hyj hyOji
    exact (hAt.2.2.2.2.2.2.1 (C.Q y.1 ab1 ab2 y.2).1 j i (C.Q y.1 ab1 ab2 y.2).2 hyj hyOji).2.symm
  have hφ_diff : DifferentiableAt ℂ (C.phi j i) (atlasCoord C.phi (C.Q x ab1 ab2 z) j) :=
    (hAt.2.2.2.1 j i).differentiableAt ((hAt.2.1 j i).1.mem_nhds hj_to_i)
  exact (hφ_diff.comp (x, z) hDiff_j).congr_of_eventuallyEq heq_ev

private theorem j6_sky_ker_dq_null {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField)
    (x : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι)
    (hSkyAt : IsSkyAt C.O C.phi C.alpha C.c C.Q x)
    (hQhol : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z))
    (hrec : ∀ (v : MPt) (w : ℂ × ℂ),
      fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
      ∀ u : MPt, metricPair (g x) v u = affineVerticalPairing C x ab1 ab2 z i v w u)
    (hin : AtlasInChart C.O (C.Q x ab1 ab2 z) i)
    (v : MPt) (w : ℂ × ℂ)
    (hker : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0) :
    metricPair (g x) v v = 0 := by
  rw [hrec v w hker v]
  unfold affineVerticalPairing skyKod
  let F : MPt × (ℂ × ℂ) → Fin 5 → ℂ := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
  have h1 : fderiv ℂ (fun x' : MPt => F (x', z)) x v = fderiv ℂ F (x, z) (v, 0) := by
    have hpair : HasFDerivAt (fun x' : MPt => (x', z))
        ((ContinuousLinearMap.id ℂ MPt).prod (0 : MPt →L[ℂ] (ℂ × ℂ))) x :=
      (hasFDerivAt_id (𝕜 := ℂ) x).prodMk (hasFDerivAt_const z x)
    have hc := (hQhol.hasFDerivAt.comp x hpair).fderiv
    exact congrArg (fun L : MPt →L[ℂ] (Fin 5 → ℂ) => L v) hc
  have h2 : fderiv ℂ (fun z' : ℂ × ℂ => F (x, z')) z w = fderiv ℂ F (x, z) (0, w) := by
    have hpair : HasFDerivAt (fun z' : ℂ × ℂ => (x, z'))
        ((0 : (ℂ × ℂ) →L[ℂ] MPt).prod (ContinuousLinearMap.id ℂ (ℂ × ℂ))) z :=
      (hasFDerivAt_const x z).prodMk (hasFDerivAt_id (𝕜 := ℂ) z)
    have hc := (hQhol.hasFDerivAt.comp z hpair).fderiv
    exact congrArg (fun L : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) => L w) hc
  have hsplit : fderiv ℂ F (x, z) (v, w) =
      fderiv ℂ (fun x' => F (x', z)) x v + fderiv ℂ (fun z' => F (x, z')) z w := by
    rw [h1, h2, ← map_add]
    congr 1
    ext <;> simp
  have hleg := hSkyAt.2.2.1 ab1 ab2 z i hin w
  have hα0 : C.alpha i (atlasCoord C.phi (C.Q x ab1 ab2 z) i)
      (fderiv ℂ (fun x' => F (x', z)) x v) = 0 := by
    have h := congrArg (C.alpha i (atlasCoord C.phi (C.Q x ab1 ab2 z) i)) hker
    change C.alpha i (atlasCoord C.phi (C.Q x ab1 ab2 z) i) (fderiv ℂ F (x, z) (v, w)) = _ at h
    rw [hsplit, map_add, map_zero, hleg, add_zero] at h
    exact h
  change fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) *
      C.alpha i (atlasCoord C.phi (C.Q x ab1 ab2 z) i) (fderiv ℂ (fun x' => F (x', z)) x v) = 0
  rw [hα0, mul_zero]

private theorem j6_sky_null_parallel_all
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    {ι : Type} (C : CalibratedAffineTuple ι)
    (hSkyInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hAffTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a)
    (hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau)
    (hMark : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
        ∀ u : MPt, affineVerticalPairing C 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u)
    {g : MetricField} (hrec : CalibratedAffineRecovers C g)
    {ω : Point → ℂ} (hω : AnalyticAt ℂ ω 0) (hω0 : ω 0 ≠ 0) :
    let gAux := normalRescaledMetric g ω
    ∀ᶠ x in 𝓝 (0 : Point), ∀ s : Point → Fin 6 → ℂ,
      (J2IsSkyRayParallelAt C gAux s x ↔ J2IsNullRayParallelAt gAux s x) ∧
      (J2IsNullRayParallelAt gAux s x ↔ ∀ v : Point, normalTractorD gAux s x v = 0) := by
  dsimp only
  let gAux := normalRescaledMetric g ω
  obtain ⟨W_geo, hW_geo, _, _, hTSG_ex⟩ :=
    (h57d.2.2.1.2.1 ι C hSkyInc hAffTor hLift hMark).2.2 g hrec
  obtain ⟨W_hol, hW_hol, hQhol⟩ := hSkyInc.2.2.1
  have hω_ne : ∀ᶠ x in 𝓝 (0 : Point), ω x ≠ 0 := hω.continuousAt.eventually_ne hω0
  filter_upwards [hW_geo, hW_hol, hSkyInc.2.2.2, hrec.2, hω_ne] with x hxW hxHol hxSky hxRec hxω s
  have hxSym : ∀ a b : Index, gAux x a b = gAux x b a := fun a b => by
    simp [gAux, normalRescaledMetric, hxRec.1 a b]
  have hxDet : (gAux x).det ≠ 0 := by
    have hd : (gAux x).det = (ω x ^ 2) ^ Fintype.card Index * (g x).det := by
      simp [gAux, normalRescaledMetric]
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hxω)) hxRec.2.1
  have hnull_eq : ∀ v : Point, metricPair (gAux x) v v = 0 ↔ metricPair (g x) v v = 0 := by
    intro v
    have hpair : metricPair (gAux x) v v = ω x ^ 2 * metricPair (g x) v v := by
      simp [gAux, normalRescaledMetric, metricPair, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hpair, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (pow_ne_zero 2 hxω), fun h => Or.inr h⟩
  have h1 : J2IsSkyRayParallelAt C gAux s x ↔ J2IsNullRayParallelAt gAux s x := by
    constructor
    · intro hSky v hv
      by_cases hv0 : v = 0
      · subst hv0
        have hIn0 : AtlasInChart C.O (C.Q x false false (0, 0)) (C.Q x false false (0, 0)).1 :=
          (hxSky.1 false false (0, 0) false false (0, 0)
            ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
        exact hSky false false (0, 0) (C.Q x false false (0, 0)).1 hIn0 0 0 (map_zero _)
      · obtain ⟨i, zc, ab1, ab2, gamma, z, e, f, Dom, Sgr, lam, hlam, h0Dom, hg0_eq, hdg0, hTSG⟩ :=
          hTSG_ex x hxW v hv0 ((hnull_eq v).mp hv)
        have hIn0 : AtlasInChart C.O (C.Q x ab1 ab2 (z 0)) i := by
          rw [← hg0_eq]; exact (hTSG.2.2.2.2.2.2 0 h0Dom).1
        have hQ_at := j6_diffAt_atlasCoord_Q C hSkyInc.1 ab1 ab2 (hQhol ab1 ab2) hxHol (z 0) i hIn0
        have hg_diff : DifferentiableAt ℂ gamma 0 :=
          hTSG.2.2.2.1.differentiableAt (hTSG.2.2.1.mem_nhds h0Dom)
        have hz_diff : DifferentiableAt ℂ z 0 :=
          hTSG.2.2.2.2.1.differentiableAt (hTSG.2.2.1.mem_nhds h0Dom)
        have hcomp_d : HasDerivAt (fun u => atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i)
            (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)
              (x, z 0) (lam • v, deriv z 0)) 0 := by
          have hpair_fd : HasFDerivAt (fun u => (gamma u, z u))
              ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (lam • v)).prod
                (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv z 0))) 0 := by
            rw [← hdg0]
            exact hg_diff.hasDerivAt.hasFDerivAt.prodMk hz_diff.hasDerivAt.hasFDerivAt
          have hQ_at' : HasFDerivAt
              (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)
              (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i)
                (x, z 0)) (gamma 0, z 0) := by
            rw [hg0_eq]; exact hQ_at.hasFDerivAt
          have hcomp0 := (hQ_at'.comp (0 : ℂ) hpair_fd).hasDerivAt
          refine hcomp0.congr_deriv ?_
          simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.smulRight_apply]
        have hconst_d : HasDerivAt (fun u => atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i) 0 0 :=
          (hasDerivAt_const (0 : ℂ) zc).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hTSG.2.2.1.mem_nhds h0Dom) fun u hu => (hTSG.2.2.2.2.2.2 u hu).2.1)
        have hker := hcomp_d.unique hconst_d
        have hDlam := hSky ab1 ab2 (z 0) i hIn0 (lam • v) (deriv z 0) hker
        have hDsmul : normalTractorD gAux s x (lam • v) = lam • normalTractorD gAux s x v := by
          unfold normalTractorD normalCovariantDerivative christoffelAction metricPair
          funext q
          fin_cases q <;>
            simp [trVec, trUnIdx, map_smul, Matrix.mulVec, dotProduct, Finset.mul_sum,
              Pi.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_sub, mul_add]
        rw [hDsmul] at hDlam
        exact (smul_eq_zero.mp hDlam).resolve_left hlam
    · intro hNull ab1 ab2 z i hin v w hker
      have hQ_at := j6_diffAt_atlasCoord_Q C hSkyInc.1 ab1 ab2 (hQhol ab1 ab2) hxHol z i hin
      exact hNull v ((hnull_eq v).mpr (j6_sky_ker_dq_null C g x ab1 ab2 z i hxSky
        hQ_at (hxRec.2.2 ab1 ab2 z i hin) hin v w hker))
  exact ⟨h1, hi3b.2.2.1.2 gAux s x hxSym hxDet⟩

private theorem j6_part2_pencil_basic
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (Ex : Matrix (Fin 4) (Fin 4) ℂ) (k : Point) (a b : ℂ)
    (hdet : Ex.det = 1) (hk_ne : k ≠ 0) (hk_null : metricPair FixedTangent.metric k k = 0)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    Module.finrank ℂ (j6TransportedPencilPlane Ex (i3SolderMat k) a b) = 2 ∧
    (j6TransportedPencilPlane Ex (i3SolderMat k) a b : Set (Fin 4 → ℂ)) =
      (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex
        (j4PencilMat (i3SolderMat k) a b))) : Set (Fin 4 → ℂ)) ∧
    (j6TransportedPencilPlane Ex (i3SolderMat k) 1 0 : Set (Fin 4 → ℂ)) =
      (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex (i3ExteriorSquareOfTractor trX))) :
        Set (Fin 4 → ℂ)) := by
  have hEx_u : IsUnit Ex.det := by rw [hdet]; exact isUnit_one
  have hEx_mul : Ex * Ex⁻¹ = 1 := Matrix.mul_nonsing_inv Ex hEx_u
  have hEx_lmul : Ex⁻¹ * Ex = 1 := Matrix.nonsing_inv_mul Ex hEx_u
  have hInj : Function.Injective (Matrix.toLin' Ex) := by
    intro x y hxy
    have h1 : (Ex⁻¹ * Ex).mulVec x = (Ex⁻¹ * Ex).mulVec y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (Ex⁻¹.mulVec) hxy
    simpa [hEx_lmul] using h1
  have hnull : j4IsNullWithUnit (i3SolderMat k) := (hj4.2.2.1.2.2.2.2 k hk_ne hk_null).1
  rcases hj4.2.2.2.1.1 ℂ (i3SolderMat k) hnull with
    ⟨k₀, α, e, w, hk₀, _, houter, hαe, hαw, hdetew, _, _⟩
  have hprim : j4IsPrimitivePair a b := by
    rcases hab with ha | hb
    · exact Or.inl (isUnit_iff_ne_zero.mpr ha)
    · exact Or.inr (isUnit_iff_ne_zero.mpr hb)
  have h4b := (hj4.2.2.2.1.2.1 ℂ k₀ α e w hk₀ hαe hαw hdetew).1 a b hprim
  have hker_eq : j4PencilKer (i3SolderMat k) a b =
      Submodule.span ℂ {j4PencilGen1 e, j4PencilGen2 k₀ w a b} := by
    rw [houter]; exact h4b.1
  have hLI : LinearIndependent ℂ (![j4PencilGen1 e, j4PencilGen2 k₀ w a b] : Fin 2 → Fin 4 → ℂ) :=
    h4b.2.1
  have hfin2 : Module.finrank ℂ (j4PencilKer (i3SolderMat k) a b) = 2 := by
    rw [hker_eq]
    have hrange : Set.range (![j4PencilGen1 e, j4PencilGen2 k₀ w a b] : Fin 2 → Fin 4 → ℂ) =
        {j4PencilGen1 e, j4PencilGen2 k₀ w a b} := by
      ext v
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hrange, finrank_span_eq_card hLI]
    simp
  have hker_pb : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ),
      (Submodule.map (Matrix.toLin' Ex) (LinearMap.ker (Matrix.toLin' M)) : Set (Fin 4 → ℂ)) =
        (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex M)) : Set (Fin 4 → ℂ)) := by
    intro M
    ext y
    simp only [j3PullbackTwoForm, SetLike.mem_coe, Submodule.mem_map, LinearMap.mem_ker,
      Matrix.toLin'_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hEx_lmul, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    · intro hy
      refine ⟨Ex⁻¹.mulVec y, ?_, ?_⟩
      · have hTr : Ex.transpose * (Ex⁻¹).transpose = 1 := by
          rw [← Matrix.transpose_mul, hEx_lmul, Matrix.transpose_one]
        have h1 : Ex.transpose.mulVec (((Ex⁻¹).transpose * M * Ex⁻¹).mulVec y) = 0 := by
          rw [hy, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hTr, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
        exact h1
      · rw [Matrix.mulVec_mulVec, hEx_mul, Matrix.one_mulVec]
  refine ⟨?_, hker_pb (j4PencilMat (i3SolderMat k) a b), ?_⟩
  · unfold j6TransportedPencilPlane
    exact ((Submodule.equivMapOfInjective (Matrix.toLin' Ex) hInj
      (j4PencilKer (i3SolderMat k) a b)).finrank_eq).symm.trans hfin2
  · have hmat10 : j4PencilMat (i3SolderMat k) 1 0 = i3ExteriorSquareOfTractor trX := by
      have h := hj4.2.2.1.2.2.1 1 0 k
      simpa using h.symm
    simpa only [j6TransportedPencilPlane, j4PencilKer, hmat10] using
      hker_pb (j4PencilMat (i3SolderMat k) 1 0)

private theorem j6_pencil_flag_sandwich
    (κ π : Fin 2 → ℂ) (hπ : π ≠ 0) (c₁ c₂ : ℂ) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    j2FlagLine π ≤ j4PencilKer (j2NullSolder κ π) c₁ c₂ ∧
    j4PencilKer (j2NullSolder κ π) c₁ c₂ ≤ j2FlagHyperplane κ := by
  refine ⟨?_, ?_⟩
  · rw [j2FlagLine, Submodule.span_singleton_le_iff_mem]
    rw [j4PencilKer, LinearMap.mem_ker, Matrix.toLin'_apply]
    funext i
    fin_cases i <;>
      simp [j4PencilMat, j2NullSolder, j2FlagVec, j2LowerSpinor, i3TwistorCol,
        i3ExteriorSquareMapOver, i3SympJOver, i3Block4, i3SympJ,
        Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
  · intro v hv
    rw [j4PencilKer, LinearMap.mem_ker, Matrix.toLin'_apply] at hv
    rw [j2FlagHyperplane, LinearMap.mem_ker, Matrix.toLin'_apply]
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp only [j4PencilMat, j2NullSolder, i3ExteriorSquareMapOver, i3SympJOver, i3Block4,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Pi.zero_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h0 h1 h2 h3
    funext u
    simp only [j2CovecMat, j2FlagCovec, j2LowerSpinor, i3TwistorCol, i3SympJ, i3SympJOver,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    rcases hc with hc1 | hc2
    · apply mul_left_cancel₀ hc1
      linear_combination -(κ 0 * h0 + κ 1 * h1)
    · have hπ01 : π 0 ≠ 0 ∨ π 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hπ; funext r; fin_cases r <;> [exact h.1; exact h.2]
      rcases hπ01 with hπ0 | hπ1
      · apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (mul_ne_zero hc2 hπ0))
        linear_combination h2
      · apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (mul_ne_zero hc2 hπ1))
        linear_combination h3

private theorem j6_analyticAt_comp_pair
    {E F₁ F₂ G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {h : F₁ × F₂ → G} {f₁ : E → F₁} {f₂ : E → F₂} {x : E} {y₁ : F₁} {y₂ : F₂}
    (hh : AnalyticAt ℂ h (y₁, y₂))
    (hf₁ : AnalyticAt ℂ f₁ x) (hf₂ : AnalyticAt ℂ f₂ x)
    (hy₁ : f₁ x = y₁) (hy₂ : f₂ x = y₂) :
    AnalyticAt ℂ (fun p => h (f₁ p, f₂ p)) x :=
  hh.comp_of_eq (hf₁.prod hf₂) (Prod.ext hy₁ hy₂)

private theorem j6_hasDerivAt_mat_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℂ → Matrix n n ℂ} {dM : Matrix n n ℂ} {t : ℂ}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun s => M s i j) t)
    (hDet : (M t).det ≠ 0)
    (hDer : ∀ i j : n, HasDerivAt (fun s => M s i j) (dM i j) t) :
    ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (-((M t)⁻¹ * dM * (M t)⁻¹) i j) t := by
  have hInvAn : ∀ i j : n, AnalyticAt ℂ (fun s => (M s)⁻¹ i j) t :=
    j6_analyticAt_inv hAn hDet
  let dMinv : Matrix n n ℂ := Matrix.of fun i j => deriv (fun s => (M s)⁻¹ i j) t
  have hInvDer : ∀ i j : n, HasDerivAt (fun s => (M s)⁻¹ i j) (dMinv i j) t :=
    fun i j => (hInvAn i j).differentiableAt.hasDerivAt
  have hDetCont : ContinuousAt (fun s => (M s).det) t := (j6_analyticAt_det hAn).continuousAt
  have hEvUnit : ∀ᶠ s in 𝓝 t, IsUnit (M s).det :=
    Filter.Eventually.mono (hDetCont.preimage_mem_nhds (isOpen_ne.mem_nhds hDet)) fun _ hs =>
      isUnit_iff_ne_zero.mpr hs
  have hProdEq : ∀ i j : n, (dM * (M t)⁻¹ + M t * dMinv) i j = 0 := by
    intro i j
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (hDer i k).fun_mul (hInvDer k j))
    have hev : (fun s => ∑ k : n, M s i k * (M s)⁻¹ k j) =ᶠ[𝓝 t]
        (fun _ => (1 : Matrix n n ℂ) i j) :=
      hEvUnit.mono fun s hs => by
        have h1 := Matrix.mul_nonsing_inv (M s) hs
        simpa [Matrix.mul_apply] using congrArg (fun A : Matrix n n ℂ => A i j) h1
    have h0 := (hsum.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t _)
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, add_comm] using h0
  have hMatEq : dM * (M t)⁻¹ + M t * dMinv = 0 := Matrix.ext hProdEq
  have hL : (M t)⁻¹ * M t = 1 := Matrix.nonsing_inv_mul (M t) (isUnit_iff_ne_zero.mpr hDet)
  have hdMinv : dMinv = -((M t)⁻¹ * dM * (M t)⁻¹) := by
    have h1 : (M t)⁻¹ * (dM * (M t)⁻¹ + M t * dMinv) = 0 := by rw [hMatEq, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  intro i j
  have h := hInvDer i j
  rw [hdMinv] at h
  exact h

private theorem j6_hasDerivAt_det2_ode
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hTr : SpinConnectionAlgebra.TraceFree U)
    (hDer : ∀ i j : Fin 2, HasDerivAt (fun s => A s i j) (-(U * A t) i j) t) :
    HasDerivAt (fun s => (A s).det) 0 t := by
  have hEq : (fun s => (A s).det) = fun s => A s 0 0 * A s 1 1 - A s 0 1 * A s 1 0 := by
    funext s; exact Matrix.det_fin_two (A s)
  rw [hEq]
  have h := ((hDer 0 0).fun_mul (hDer 1 1)).fun_sub ((hDer 0 1).fun_mul (hDer 1 0))
  refine h.congr_deriv ?_
  have ht : U 0 0 + U 1 1 = 0 := by simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hTr
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -(A t 0 0 * A t 1 1 - A t 0 1 * A t 1 0) * ht

private theorem j6_sl2_inv_eq_adj {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 1) :
    A⁻¹ = i3Adjugate2 A := by
  apply Matrix.inv_eq_right_inv
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hd
  · ring
  · ring
  · linear_combination hd

private theorem j6_sl2_inv_hasDerivAt_ode
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hDetEv : ∀ᶠ s in 𝓝 t, (A s).det = 1)
    (hTr : SpinConnectionAlgebra.TraceFree U)
    (hDer : ∀ i j : Fin 2, HasDerivAt (fun s => A s i j) (-(U * A t) i j) t) :
    ∀ i j : Fin 2, HasDerivAt (fun s => (A s)⁻¹ i j) (((A t)⁻¹ * U) i j) t := by
  have ht : U 0 0 + U 1 1 = 0 := by simpa [SpinConnectionAlgebra.TraceFree, Fin.sum_univ_two] using hTr
  have hDet_t : (A t).det = 1 := hDetEv.self_of_nhds
  intro i j
  have hEv : (fun s => (A s)⁻¹ i j) =ᶠ[𝓝 t] fun s => i3Adjugate2 (A s) i j :=
    hDetEv.mono fun s hs => by dsimp only; rw [j6_sl2_inv_eq_adj hs]
  rw [j6_sl2_inv_eq_adj hDet_t]
  fin_cases i <;> fin_cases j
  · refine ((hDer 1 1).congr_of_eventuallyEq hEv).congr_deriv ?_
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -A t 1 1 * ht
  · refine (((hDer 0 1).neg).congr_of_eventuallyEq hEv).congr_deriv ?_
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination A t 0 1 * ht
  · refine (((hDer 1 0).neg).congr_of_eventuallyEq hEv).congr_deriv ?_
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination A t 1 0 * ht
  · refine ((hDer 0 0).congr_of_eventuallyEq hEv).congr_deriv ?_
    simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -A t 0 0 * ht

private theorem j6_vectorMatrix_inv_hasDerivAt
    {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {U V : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hDetA : ∀ᶠ s in 𝓝 t, (A s).det = 1) (hDetB : ∀ᶠ s in 𝓝 t, (B s).det = 1)
    (hTrU : SpinConnectionAlgebra.TraceFree U) (hTrV : SpinConnectionAlgebra.TraceFree V)
    (hDerA : ∀ i j : Fin 2, HasDerivAt (fun s => A s i j) (-(U * A t) i j) t)
    (hDerB : ∀ i j : Fin 2, HasDerivAt (fun s => B s i j) (-(V * B t) i j) t) :
    let Minv : ℂ → Matrix Index Index ℂ := fun s i j => (A s)⁻¹ i.1 j.1 * (B s)⁻¹ i.2 j.2
    ∀ i j : Index, HasDerivAt (fun s => Minv s i j)
      ((Minv t * SpinConnectionAlgebra.tensorSum U V) i j) t := by
  intro Minv i j
  have hA := j6_sl2_inv_hasDerivAt_ode hDetA hTrU hDerA i.1 j.1
  have hB := j6_sl2_inv_hasDerivAt_ode hDetB hTrV hDerB i.2 j.2
  refine (hA.fun_mul hB).congr_deriv ?_
  rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
  change (((A t)⁻¹ * U) a b * (B t)⁻¹ a' b' + (A t)⁻¹ a b * ((B t)⁻¹ * V) a' b') =
    (Minv t * SpinConnectionAlgebra.tensorSum U V) (a, a') (b, b')
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Minv, SpinConnectionAlgebra.tensorSum, mul_add, Finset.sum_add_distrib,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => by ring
  · rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun x _ => by ring

private theorem j6_kron_one (a a' b b' : Fin 2) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) a b * (1 : Matrix (Fin 2) (Fin 2) ℂ) a' b' =
      (1 : Matrix Index Index ℂ) (a, a') (b, b') := by
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : a' = b' <;> simp [h1, h2]

private theorem j6_block4_diag_mul_topLeft (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    (i3Block4 U 0 0 V * P) (Fin.castAdd 2 i) (Fin.castAdd 2 j) =
      (U * Matrix.of (fun r s : Fin 2 => P (Fin.castAdd 2 r) (Fin.castAdd 2 s))) i j := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [i3Block4]

private theorem j6_block4_diag_mul_botRight (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    (i3Block4 U 0 0 V * P) (Fin.natAdd 2 i) (Fin.natAdd 2 j) =
      (V * Matrix.of (fun r s : Fin 2 => P (Fin.natAdd 2 r) (Fin.natAdd 2 s))) i j := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [i3Block4]

private theorem j6_smul_block4_diag (c : ℂ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    i3Block4 (c • U) 0 0 (c • V) = c • i3Block4 U 0 0 V := by
  simpa only [smul_zero] using j6_block4_smul c U 0 0 V

private theorem j6_lt_of_lt_div_five {a r : ℝ} (hr : 0 < r) (h : a < r / 5) : a < r := by
  linarith only [hr, h]

private theorem j6_scaled_ray_ode
    {Γ : (Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {G : (Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {A_ray : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {r_ode T_loc c : ℝ} {x k : Point}
    (hTloc_pos : 0 < T_loc) (hc_ne : (c : ℂ) ≠ 0)
    (hG_init : ∀ p ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode, G (p.1, 0) = 1)
    (hG_ode : ∀ p ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode, ∀ i j : Fin 4,
      HasDerivAt (fun ζ => G (p.1, ζ) i j) (-(Γ p * G p) i j) p.2)
    (hmem : ∀ t : ℂ, ‖t‖ < T_loc → ((x, (c : ℂ) • k), t / (c : ℂ)) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode)
    (hΓ_sc : ∀ t : ℂ, ‖t‖ < T_loc → Γ ((x, (c : ℂ) • k), t / (c : ℂ)) = (c : ℂ) • A_ray t) :
    J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc) A_ray (fun t => G ((x, (c : ℂ) • k), t / (c : ℂ))) := by
  refine ⟨by simpa using hTloc_pos, ?_, ?_⟩
  · simpa only [zero_div] using hG_init ((x, (c : ℂ) • k), 0) (by simpa [zero_div] using hmem 0 (by simpa using hTloc_pos))
  · intro t ht i j
    have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hdG := hG_ode ((x, (c : ℂ) • k), t / (c : ℂ)) (hmem t ht') i j
    have hcomp := hdG.comp t ((hasDerivAt_id t).div_const (c : ℂ))
    refine hcomp.congr_deriv ?_
    change -(Γ ((x, (c : ℂ) • k), t / (c : ℂ)) * G ((x, (c : ℂ) • k), t / (c : ℂ))) i j * (1 / (c : ℂ)) =
      -(A_ray t * G ((x, (c : ℂ) • k), t / (c : ℂ))) i j
    rw [hΓ_sc t ht', Matrix.smul_mul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp [hc_ne]

private theorem j6_curved_parallel_spinors
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {Λ : ℂ} {gE : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {R K T r_loc T_loc : ℝ} {P_spin_t : ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {x k : Point} (κ₀ π₀ : Fin 2 → ℂ)
    (hTloc_pos : 0 < T_loc) (hrloc_le_R : r_loc ≤ R) (hTloc_le_T : T_loc ≤ T)
    (hx : ‖x‖ < r_loc) (hk : ‖k‖ < K) (hk_eq : k = (F x).mulVec (spinCovector κ₀ π₀))
    (hgRegR : ∀ y : Point, ‖y‖ < R → (∀ a b, AnalyticAt ℂ (fun z => gE z a b) y) ∧
      (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0)
    (hRadR : IsRadialFrameOn gE R F)
    (hγAn : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T))
    (hγGeo : IsGeodesicFlowOn gE R K T γ)
    (hγ_stay : ∀ t : ℂ, ‖t‖ < T_loc → ‖γ x k t‖ < R)
    (hPs_ode : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
      (fun t => i3Block4
        (SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))) 0 0
        (SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)))) P_spin_t) :
    let U_ray : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
      SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))
    let V_ray : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
      SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))
    ∃ κ π : ℂ → Fin 2 → ℂ,
      J2IsSpinorParallelOn (Metric.ball (0 : ℂ) T_loc) U_ray V_ray κ π ∧
      κ 0 = κ₀ ∧ π 0 = π₀ ∧
      ∀ t ∈ Metric.ball (0 : ℂ) T_loc,
        (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t) = spinCovector (κ t) (π t) := by
  intro U_ray V_ray
  let As : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t i j => P_spin_t t (Fin.castAdd 2 i) (Fin.castAdd 2 j)
  let Bs : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t i j => P_spin_t t (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hAs0 : As 0 = 1 := by
    ext i j; simp only [As, hPs_ode.2.1, Matrix.one_apply, Fin.castAdd_inj]
  have hBs0 : Bs 0 = 1 := by
    ext i j; simp only [Bs, hPs_ode.2.1, Matrix.one_apply, Fin.natAdd_inj]
  have hAs_der : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, ∀ i j : Fin 2,
      HasDerivAt (fun s => As s i j) (-(U_ray t * As t) i j) t := by
    intro t ht i j
    refine (hPs_ode.2.2 t ht (Fin.castAdd 2 i) (Fin.castAdd 2 j)).congr_deriv ?_
    exact congrArg Neg.neg (j6_block4_diag_mul_topLeft (U_ray t) (V_ray t) (P_spin_t t) i j)
  have hBs_der : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, ∀ i j : Fin 2,
      HasDerivAt (fun s => Bs s i j) (-(V_ray t * Bs t) i j) t := by
    intro t ht i j
    refine (hPs_ode.2.2 t ht (Fin.natAdd 2 i) (Fin.natAdd 2 j)).congr_deriv ?_
    exact congrArg Neg.neg (j6_block4_diag_mul_botRight (U_ray t) (V_ray t) (P_spin_t t) i j)
  have hSkew : ∀ t ∈ Metric.ball (0 : ℂ) T_loc,
      SpinConnectionAlgebra.TraceFree (U_ray t) ∧ SpinConnectionAlgebra.TraceFree (V_ray t) ∧
      j6FrameConn gE F (γ x k t) (deriv (γ x k) t) =
        SpinConnectionAlgebra.tensorSum (U_ray t) (V_ray t) := by
    intro t ht
    have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hs := j6_frameConn_eta_skew (Λ := Λ) hj2 (hγ_stay t ht') hgRegR hRadR (deriv (γ x k) t)
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have hDetA : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, (As t).det = 1 := fun t ht => by
    have h0 := j6_const_of_hasDerivAt_zero (s0 := (0 : ℂ)) (convex_ball 0 T_loc) (by simpa using hTloc_pos) ht
      (fun s hs => j6_hasDerivAt_det2_ode (hSkew s hs).1 (hAs_der s hs))
    rwa [hAs0, Matrix.det_one] at h0
  have hDetB : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, (Bs t).det = 1 := fun t ht => by
    have h0 := j6_const_of_hasDerivAt_zero (s0 := (0 : ℂ)) (convex_ball 0 T_loc) (by simpa using hTloc_pos) ht
      (fun s hs => j6_hasDerivAt_det2_ode (hSkew s hs).2.1 (hBs_der s hs))
    rwa [hBs0, Matrix.det_one] at h0
  let κ : ℂ → Fin 2 → ℂ := fun t => (As t).mulVec κ₀
  let π : ℂ → Fin 2 → ℂ := fun t => (Bs t).mulVec π₀
  have hPar : J2IsSpinorParallelOn (Metric.ball (0 : ℂ) T_loc) U_ray V_ray κ π := by
    refine ⟨fun t ht => ⟨(hSkew t ht).1, (hSkew t ht).2.1⟩, fun t ht a => ⟨?_, ?_⟩⟩
    · have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => (hAs_der t ht a b).mul_const (κ₀ b))
      refine hs.congr_deriv ?_
      simp only [κ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => (hBs_der t ht a b).mul_const (π₀ b))
      refine hs.congr_deriv ?_
      simp only [π, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  refine ⟨κ, π, hPar, by simp [κ, hAs0], by simp [π, hBs0], ?_⟩
  let v_F : ℂ → Point := fun t => (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t)
  let Minv : ℂ → Matrix Index Index ℂ := fun t i j => (As t)⁻¹ i.1 j.1 * (Bs t)⁻¹ i.2 j.2
  have hγ_an_t : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, AnalyticAt ℂ (γ x k) t := by
    intro t ht
    have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hq : (x, k, t) ∈ flowDom R K T := ⟨hx.trans_le hrloc_le_R, hk, ht'.trans_le hTloc_le_T⟩
    have hinj : AnalyticAt ℂ (fun s : ℂ => (x, k, s)) t :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    exact (hγAn (x, k, t) hq).comp_of_eq hinj rfl
  have hvF_der : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, ∀ i : Index,
      HasDerivAt (fun s => v_F s i) (-((j6FrameConn gE F (γ x k t) (deriv (γ x k) t)).mulVec (v_F t)) i) t := by
    intro t ht i
    have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    have hstay := hγ_stay t ht'
    have hstayB : γ x k t ∈ Metric.ball (0 : Point) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hstay
    have hF_an_t : ∀ m r, AnalyticAt ℂ (fun s => F (γ x k s) m r) t := fun m r =>
      ((hRadR.2 _ hstayB).1 m r).comp (hγ_an_t t ht)
    have hFdet_t : (F (γ x k t)).det ≠ 0 := j6_frame_det_ne_zero (hRadR.2 _ hstayB).2.1
    let dF : Matrix Index Index ℂ := Matrix.of fun m r =>
      ∑ a : Index, deriv (γ x k) t a * coordPartial a (fun z => F z m r) (γ x k t)
    have hF_der_t : ∀ m r, HasDerivAt (fun s => F (γ x k s) m r) (dF m r) t := by
      intro m r
      have hFfd := ((hRadR.2 _ hstayB).1 m r).differentiableAt.hasFDerivAt
      have hcomp := hFfd.comp_hasDerivAt t (hγ_an_t t ht).differentiableAt.hasDerivAt
      refine hcomp.congr_deriv ?_
      have hdecomp : deriv (γ x k) t = ∑ a : Index, deriv (γ x k) t a • Pi.single a (1 : ℂ) := by
        funext b; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      dsimp only [dF, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]
      congr 1
      have hfd' : HasFDerivAt (fun z => F z m r) (fderiv ℂ (fun z => F z m r) (γ x k t)) (shift (γ x k t) a 0) := by
        simpa [shift_zero] using hFfd
      exact (hfd'.comp_hasDerivAt 0 (j6_hasDerivAt_shift (γ x k t) a)).deriv.symm
    have hFinv_der := j6_hasDerivAt_mat_inv hF_an_t hFdet_t hF_der_t
    have hγdd := (hγGeo.2 x k (hx.trans_le hrloc_le_R) hk).2.2 t (ht'.trans_le hTloc_le_T)
    have hγd_der : ∀ m : Index, HasDerivAt (fun s => deriv (γ x k) s m)
        (-christoffelAction gE (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t) m) t :=
      fun m => (j6_hasDerivAt_pi.mp hγdd) m
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun m _ =>
      (hFinv_der i m).fun_mul (hγd_der m))
    refine hsum.congr_deriv ?_
    have hFmul : F (γ x k t) * (F (γ x k t))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFdet_t)
    have hF_vF : (F (γ x k t)).mulVec (v_F t) = deriv (γ x k) t := by
      simp only [v_F, Matrix.mulVec_mulVec, hFmul, Matrix.one_mulVec]
    let gS : MetricField := fun z => (1 / 2 : ℂ) • (gE z + (gE z).transpose)
    have hgS_ev : gS =ᶠ[𝓝 (γ x k t)] gE :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hstayB) fun z hz => by
        have hz' : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
        ext a b; simp [gS, (hgRegR z hz').2.1 a b]; ring
    have hconn_eq : ∀ a n m,
        connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k t) a n m =
        connection gE (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gE) (γ x k t) a n m := by
      intro a n m
      have hmf : metricFirst gS (γ x k t) = metricFirst gE (γ x k t) := by
        funext a' b' c'
        exact j6_coordPartial_congr (hgS_ev.mono fun z hz => congrFun (congrFun hz b') c') a'
      simp [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, hmf, hgS_ev.self_of_nhds]
    have hchr : christoffelAction gE (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t) =
        (Matrix.of fun m r => ∑ a : Index, ∑ n : Index,
          connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k t) a n m *
            deriv (γ x k) t a * F (γ x k t) n r).mulVec (v_F t) := by
      funext m
      rw [← hF_vF]
      simp only [christoffelAction, Matrix.mulVec, dotProduct, Matrix.of_apply, hconn_eq,
        Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring
    have hdF_vF : dF.mulVec (v_F t) = (dF * (F (γ x k t))⁻¹).mulVec (deriv (γ x k) t) := by
      simp [v_F, Matrix.mulVec_mulVec]
    have hRHS : -((j6FrameConn gE F (γ x k t) (deriv (γ x k) t)).mulVec (v_F t)) i =
        -(((F (γ x k t))⁻¹ * dF * (F (γ x k t))⁻¹).mulVec (deriv (γ x k) t) i +
          ((F (γ x k t))⁻¹.mulVec (christoffelAction gE (γ x k t) (deriv (γ x k) t) (deriv (γ x k) t))) i) := by
      unfold j6FrameConn
      change -(((F (γ x k t))⁻¹ * (dF + Matrix.of fun m r => ∑ a : Index, ∑ n : Index,
        connection gS (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse gS) (γ x k t) a n m *
          deriv (γ x k) t a * F (γ x k t) n r)).mulVec (v_F t)) i = _
      rw [Matrix.mul_add, Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hdF_vF, ← hchr, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hRHS]
    simp only [Matrix.mulVec, dotProduct, neg_add, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_neg, neg_mul]
  have hConst : ∀ t ∈ Metric.ball (0 : ℂ) T_loc, ∀ i : Index,
      (Minv t).mulVec (v_F t) i = (Minv 0).mulVec (v_F 0) i := by
    intro t ht i
    refine j6_const_of_hasDerivAt_zero (f := fun s => (Minv s).mulVec (v_F s) i) (s0 := (0 : ℂ))
      (convex_ball 0 T_loc) (by simpa using hTloc_pos) ht (fun s hs => ?_)
    have hMinv_der := j6_vectorMatrix_inv_hasDerivAt
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) hDetA)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) hDetB)
      (hSkew s hs).1 (hSkew s hs).2.1 (hAs_der s hs) (hBs_der s hs)
    have hprod := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (hMinv_der i j).fun_mul (hvF_der s hs j))
    refine hprod.congr_deriv ?_
    rw [← (hSkew s hs).2.2]
    change (∑ j : Index, ((Minv s * j6FrameConn gE F (γ x k s) (deriv (γ x k) s)) i j * v_F s j +
      Minv s i j * -((j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s) j))) = 0
    rw [Finset.sum_add_distrib]
    have h1 : (∑ j : Index, (Minv s * j6FrameConn gE F (γ x k s) (deriv (γ x k) s)) i j * v_F s j) =
        (Minv s * j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s) i := rfl
    have h2 : (∑ j : Index, Minv s i j * -((j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s) j)) =
        -((Minv s).mulVec ((j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s)) i) := by
      simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
    have h3 : (Minv s * j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s) =
        (Minv s).mulVec ((j6FrameConn gE F (γ x k s) (deriv (γ x k) s)).mulVec (v_F s)) := by
      rw [← Matrix.mulVec_mulVec]
    rw [h1, h2, h3, add_neg_cancel]
  intro t ht
  have hγ0 : γ x k 0 = x := (hγGeo.2 x k (hx.trans_le hrloc_le_R) hk).1
  have hγd0 : deriv (γ x k) 0 = k := (hγGeo.2 x k (hx.trans_le hrloc_le_R) hk).2.1
  have hF0_det : (F x).det ≠ 0 :=
    j6_frame_det_ne_zero (hRadR.2 x (by simpa only [Metric.mem_ball, dist_zero_right] using hx.trans_le hrloc_le_R)).2.1
  have hvF0 : v_F 0 = spinCovector κ₀ π₀ := by
    simp only [v_F, hγ0, hγd0]
    rw [hk_eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF0_det), Matrix.one_mulVec]
  have h1inv2 : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by
    apply Matrix.inv_eq_right_inv; simp
  have hMinv0 : Minv 0 = 1 := by
    ext i j; rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
    simp only [Minv, hAs0, hBs0, h1inv2]
    exact j6_kron_one a a' b b'
  have hEq0 : (Minv t).mulVec (v_F t) = spinCovector κ₀ π₀ := by
    funext i; rw [hConst t ht i, hMinv0, Matrix.one_mulVec, hvF0]
  let Mt : Matrix Index Index ℂ := fun i j => As t i.1 j.1 * Bs t i.2 j.2
  have hM_mul : Mt * Minv t = 1 := by
    have hAu : As t * (As t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hDetA t ht]; exact isUnit_one)
    have hBu : Bs t * (Bs t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hDetB t ht]; exact isUnit_one)
    ext i j; rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hfact : (∑ x1 : Fin 2, ∑ x2 : Fin 2, Mt (a, a') (x1, x2) * Minv t (x1, x2) (b, b')) =
        (∑ x1 : Fin 2, As t a x1 * (As t)⁻¹ x1 b) * (∑ x2 : Fin 2, Bs t a' x2 * (Bs t)⁻¹ x2 b') := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
      simp only [Mt, Minv]; ring
    rw [hfact]
    have h1 : (∑ x1 : Fin 2, As t a x1 * (As t)⁻¹ x1 b) = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
      simpa [Matrix.mul_apply] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X a b) hAu
    have h2 : (∑ x2 : Fin 2, Bs t a' x2 * (Bs t)⁻¹ x2 b') = (1 : Matrix (Fin 2) (Fin 2) ℂ) a' b' := by
      simpa [Matrix.mul_apply] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X a' b') hBu
    rw [h1, h2]
    exact j6_kron_one a a' b b'
  calc v_F t = (Mt * Minv t).mulVec (v_F t) := by rw [hM_mul, Matrix.one_mulVec]
    _ = Mt.mulVec (spinCovector κ₀ π₀) := by rw [← Matrix.mulVec_mulVec, hEq0]
    _ = spinCovector (κ t) (π t) := by
        funext i; rcases i with ⟨a, a'⟩
        simp only [Mt, κ, π, spinCovector, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
        ring

private theorem j6_curved_lt_ode_data
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (h42rep : T_4_2_flow_reparam)
    {Λ : ℂ} {gE : MetricField} (hEin : IsMarkedEinsteinGerm Λ gE)
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T r_cap T_cap : ℝ}
    (hRpos : 0 < R) (h3RT : 3 * R ≤ T) (hRρ : R < ρ₀) (hKpos : 0 < K)
    (hrcap : 0 < r_cap) (hTcap : 0 < T_cap)
    (hgReg : ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => gE x a b) y) ∧
      (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0)
    (hFam : ∀ r Tm : ℝ, 0 < r → r ≤ R → Tm ≤ T →
      IsRadialFrameOn gE r F ∧ IsGeodesicFlowOn gE r K Tm γ ∧
      (∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
        ‖(F y).mulVec (nullDir d z)‖ < K) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ₀))
    (hγAn : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T))
    (hFClose : ∀ y : Point, ‖y‖ < R → ∀ a b : Index,
      ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
      ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100)
    (hγVel : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
      metricPair (gE (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (gE x) k k)
    (hHitData : IsHitFlowData gE F γ ρ₀ R K T) :
    ∃ (r_loc T_loc : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      0 < r_loc ∧ r_loc ≤ min R r_cap ∧ r_loc < R ∧ 3 * r_loc ≤ T_loc ∧
      0 < T_loc ∧ T_loc ≤ min T T_cap ∧
      IsRadialFrameOn gE R F ∧
      (∀ y : Point, ‖y‖ < R →
        (∀ a b, AnalyticAt ℂ (fun x => gE x a b) y) ∧
        (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0) ∧
      IsHitFlowData gE F γ R r_loc K T_loc ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom r_loc K T_loc)) ∧
      (∀ x k : Point, ‖x‖ < r_loc → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
          (fun t => j6EinsteinLTConn Λ gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < T_loc →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6)) ∧
      (∀ (x k : Point) (κ₀ π₀ : Fin 2 → ℂ),
        ‖x‖ < r_loc → ‖k‖ < K → k = (F x).mulVec (spinCovector κ₀ π₀) →
        ∃ κ π : ℂ → Fin 2 → ℂ,
          J2IsSpinorParallelOn (Metric.ball (0 : ℂ) T_loc)
            (fun t => SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)))
            (fun t => SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))) κ π ∧
          κ 0 = κ₀ ∧ π 0 = π₀ ∧
          ∀ t ∈ Metric.ball (0 : ℂ) T_loc,
            (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t) = spinCovector (κ t) (π t)) := by
  have hRadR : IsRadialFrameOn gE R F := (hFam R T hRpos le_rfl le_rfl).1
  have hgRegR : ∀ y : Point, ‖y‖ < R →
      (∀ a b, AnalyticAt ℂ (fun x => gE x a b) y) ∧
      (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0 :=
    fun y hy => hgReg y (hy.trans hRρ)
  -- Analyticity of γ and deriv γ at ((0, 0), 0)
  let γ_pack : (Point × Point) × ℂ → Point := fun p => γ p.1.1 p.1.2 p.2
  have hT_pos : 0 < T := by linarith only [hRpos, h3RT]
  have h0_flow : ((0 : Point), (0 : Point), (0 : ℂ)) ∈ flowDom R K T := by
    simp only [flowDom, Set.mem_ofPred_eq, norm_zero]; exact ⟨hRpos, hKpos, hT_pos⟩
  have hγ_an0 : AnalyticAt ℂ γ_pack ((0, 0), 0) := by
    let swapCLM : ((Point × Point) × ℂ) →L[ℂ] (Point × Point × ℂ) :=
      ((ContinuousLinearMap.fst ℂ Point Point).comp (ContinuousLinearMap.fst ℂ (Point × Point) ℂ)).prod
        (((ContinuousLinearMap.snd ℂ Point Point).comp (ContinuousLinearMap.fst ℂ (Point × Point) ℂ)).prod
          (ContinuousLinearMap.snd ℂ (Point × Point) ℂ))
    exact (hγAn ((0 : Point), (0 : Point), (0 : ℂ)) h0_flow).comp_of_eq (swapCLM.analyticAt ((0, 0), 0)) rfl
  have hγ_deriv_an0 : AnalyticAt ℂ (fun p : (Point × Point) × ℂ => deriv (γ p.1.1 p.1.2) p.2) ((0, 0), 0) := by
    have hEv : (fun p : (Point × Point) × ℂ => deriv (γ p.1.1 p.1.2) p.2) =ᶠ[𝓝 ((0, 0), 0)]
        fun p => fderiv ℂ γ_pack p ((0, 0), 1) := by
      filter_upwards [hγ_an0.eventually_analyticAt] with p hp
      have hinj : HasDerivAt (fun s : ℂ => ((p.1.1, p.1.2), s)) ((0, 0), 1) p.2 :=
        (hasDerivAt_const p.2 (p.1.1, p.1.2)).prodMk (hasDerivAt_id p.2)
      exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 hinj).deriv
    have hclm : AnalyticAt ℂ (fun L : ((Point × Point) × ℂ) →L[ℂ] Point => L (((0 : Point), (0 : Point)), (1 : ℂ)))
        (fderiv ℂ γ_pack ((0, 0), 0)) :=
      (ContinuousLinearMap.apply ℂ Point (((0 : Point), (0 : Point)), (1 : ℂ))).analyticAt _
    exact (hclm.comp hγ_an0.fderiv).congr hEv.symm
  have hγ0_val : γ (0 : Point) (0 : Point) 0 = 0 :=
    ((j6_hit_geo hHitData).2 0 0 (by simpa only [norm_zero] using hRpos) (by simpa only [norm_zero] using hKpos)).1
  have hγ0_der : deriv (γ (0 : Point) (0 : Point)) 0 = 0 :=
    ((j6_hit_geo hHitData).2 0 0 (by simpa only [norm_zero] using hRpos) (by simpa only [norm_zero] using hKpos)).2.1
  -- Solve both local-twistor ODE Γ and block-diagonal spinor ODE Γ_spin at ((0, 0), 0)
  let Γ : (Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun p => j6EinsteinLTConn Λ gE F (γ p.1.1 p.1.2 p.2) (deriv (γ p.1.1 p.1.2) p.2)
  have hΓ_an : ∀ i j : Fin 4, AnalyticAt ℂ (fun p => Γ p i j) ((0, 0), 0) := fun i j =>
    j6_analyticAt_comp_pair
      (h := fun q : Point × Point => j6EinsteinLTConn Λ gE F q.1 q.2 i j)
      (j6_einsteinLTConn_analyticAt hEin hRpos hRadR i j) hγ_an0 hγ_deriv_an0 hγ0_val hγ0_der
  let Γ_spin : (Point × Point) × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun p =>
    let ω := j6FrameConn gE F (γ p.1.1 p.1.2 p.2) (deriv (γ p.1.1 p.1.2) p.2)
    i3Block4 (SpinConnectionAlgebra.alpha ω) 0 0 (SpinConnectionAlgebra.beta ω)
  have hΓs_an : ∀ i j : Fin 4, AnalyticAt ℂ (fun p => Γ_spin p i j) ((0, 0), 0) := by
    have hfc := j6_frameConn_analyticAt hEin hRpos hRadR
    have hU : ∀ a b, AnalyticAt ℂ (fun q : Point × Point =>
        SpinConnectionAlgebra.alpha (j6FrameConn gE F q.1 q.2) a b) (0, 0) := fun a b =>
      analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc (a, r) (b, r))
    have hV : ∀ a b, AnalyticAt ℂ (fun q : Point × Point =>
        SpinConnectionAlgebra.beta (j6FrameConn gE F q.1 q.2) a b) (0, 0) := fun a b =>
      analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hfc (r, a) (r, b))
    have hBlk : ∀ i j : Fin 4, AnalyticAt ℂ (fun q : Point × Point =>
        i3Block4 (SpinConnectionAlgebra.alpha (j6FrameConn gE F q.1 q.2)) 0 0
          (SpinConnectionAlgebra.beta (j6FrameConn gE F q.1 q.2)) i j) (0, 0) :=
      j6_analyticAt_block4 hU (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const) hV
    intro i j
    exact j6_analyticAt_comp_pair
      (h := fun q : Point × Point => i3Block4 (SpinConnectionAlgebra.alpha (j6FrameConn gE F q.1 q.2))
        0 0 (SpinConnectionAlgebra.beta (j6FrameConn gE F q.1 q.2)) i j)
      (hBlk i j) hγ_an0 hγ_deriv_an0 hγ0_val hγ0_der
  rcases hj2.1.1 ((0 : Point), (0 : Point)) Γ hΓ_an with ⟨G, r_ode, hG_trans, _, _⟩
  rcases hG_trans with ⟨hr_ode_pos, hG_an, hG_init, hG_ode⟩
  rcases hj2.1.1 ((0 : Point), (0 : Point)) Γ_spin hΓs_an with ⟨Gs, r_sode, hGs_trans, _, _⟩
  rcases hGs_trans with ⟨hr_sode_pos, hGs_an, hGs_init, hGs_ode⟩
  -- Common scaling c > 0 and shrunk radii r_loc, T_loc respecting r_cap, T_cap, and ball 0 R
  let r_ode' : ℝ := min r_ode r_sode
  have hr_ode'_pos : 0 < r_ode' := lt_min hr_ode_pos hr_sode_pos
  let c : ℝ := min (1 / 2) (r_ode' / (2 * K))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hr_ode'_pos (by linarith only [hKpos]))
  have hc_le_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_le_div : c ≤ r_ode' / (2 * K) := min_le_right _ _
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let T_loc : ℝ := min (min T T_cap) (min (c * min T r_ode' / 2) (R / (4 * (K + 1))))
  have hTloc_pos : 0 < T_loc :=
    lt_min (lt_min hT_pos hTcap) (lt_min (div_pos (mul_pos hc_pos (lt_min hT_pos hr_ode'_pos)) (by norm_num))
      (div_pos hRpos (by linarith only [hKpos])))
  have hTloc_le_cap : T_loc ≤ min T T_cap := min_le_left _ _
  have hTloc_le_T : T_loc ≤ T := hTloc_le_cap.trans (min_le_left _ _)
  let r_loc : ℝ := min (min R r_cap) (min (r_ode' / 2) (min (T_loc / 3) (R / 4)))
  have hrloc_pos : 0 < r_loc :=
    lt_min (lt_min hRpos hrcap)
      (lt_min (by linarith only [hr_ode'_pos]) (lt_min (by linarith only [hTloc_pos]) (by linarith only [hRpos])))
  have hrloc_le_cap : r_loc ≤ min R r_cap := min_le_left _ _
  have hrloc_le_R : r_loc ≤ R := hrloc_le_cap.trans (min_le_left _ _)
  have h3rloc : 3 * r_loc ≤ T_loc := by
    have h1 : r_loc ≤ T_loc / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h1]
  have hrloc_lt_R : r_loc < R := by
    have h1 : r_loc ≤ R / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h1, hRpos]
  have hrloc_lt_rode' : r_loc < r_ode' := by
    have h1 : r_loc ≤ r_ode' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h1, hr_ode'_pos]
  have hTloc_div_c : T_loc / c < min T r_ode' := by
    have h1 : T_loc ≤ c * min T r_ode' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_lt_iff₀ hc_pos]
    have hpos : 0 < c * min T r_ode' := mul_pos hc_pos (lt_min hT_pos hr_ode'_pos)
    have hcomm : min T r_ode' * c = c * min T r_ode' := mul_comm _ _
    linarith only [h1, hpos, hcomm]
  -- Geodesics stay inside ball 0 R where F is analytic and gE-orthonormal
  have hγ_stay : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc → ‖γ x k t‖ < R := by
    intro x k t hx hk ht
    have hdiff_on : DifferentiableOn ℂ (γ x k) (Metric.ball (0 : ℂ) T) := by
      intro s hs
      have hq : (x, k, s) ∈ flowDom R K T :=
        ⟨hx.trans_le hrloc_le_R, hk, by simpa only [Metric.mem_ball, dist_zero_right] using hs⟩
      have hd := (hγAn (x, k, s) hq).differentiableAt
      have hinj : DifferentiableAt ℂ (fun u : ℂ => (x, k, u)) s :=
        differentiableAt_const _ |>.prodMk (differentiableAt_const _ |>.prodMk differentiableAt_id)
      exact (hd.comp s hinj).differentiableWithinAt
    have hbound : ∀ s ∈ Metric.ball (0 : ℂ) T, ‖deriv (γ x k) s‖ ≤ K + 1 := by
      intro s hs
      have hsT : ‖s‖ < T := by simpa only [Metric.mem_ball, dist_zero_right] using hs
      have hv := (hγVel x k s (hx.trans_le hrloc_le_R) hk hsT).1
      calc ‖deriv (γ x k) s‖ = ‖(deriv (γ x k) s - k) + k‖ := by rw [sub_add_cancel]
        _ ≤ ‖deriv (γ x k) s - k‖ + ‖k‖ := norm_add_le _ _
        _ ≤ 1 / 100 + K := by linarith only [hv, hk]
        _ ≤ K + 1 := by linarith only []
    have hmv : ‖γ x k t - γ x k 0‖ ≤ (K + 1) * ‖t - 0‖ :=
      (convex_ball (0 : ℂ) T).norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hdiff_on s hs).differentiableAt (Metric.isOpen_ball.mem_nhds hs))
        hbound (Metric.mem_ball_self hT_pos)
        (by simpa only [Metric.mem_ball, dist_zero_right] using ht.trans_le hTloc_le_T)
    have hγ0 : γ x k 0 = x := ((j6_hit_geo hHitData).2 x k (hx.trans_le hrloc_le_R) hk).1
    rw [hγ0, sub_zero] at hmv
    have hTbd : (K + 1) * ‖t‖ < R / 4 := by
      have h1 : T_loc ≤ R / (4 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hK1 : (0 : ℝ) < K + 1 := by linarith only [hKpos]
      have h2 : (K + 1) * T_loc ≤ R / 4 := by
        rw [le_div_iff₀ (show (0 : ℝ) < 4 * (K + 1) by linarith only [hK1])] at h1
        linarith only [h1]
      exact (mul_lt_mul_of_pos_left ht hK1).trans_le h2
    have hxbd : ‖x‖ < R / 4 :=
      hx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc ‖γ x k t‖ = ‖(γ x k t - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖γ x k t - x‖ + ‖x‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by linarith only [hmv, hTbd, hxbd]
      _ < R := by linarith only [hRpos]
  -- Scaled transports P_LT and P_spin
  let P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun x k t => G ((x, (c : ℂ) • k), t / (c : ℂ))
  let P_spin : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun x k t => Gs ((x, (c : ℂ) • k), t / (c : ℂ))
  have hmem_ball' : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc →
      ((x, (c : ℂ) • k), t / (c : ℂ)) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode' := by
    intro x k t hx hk ht
    rw [Metric.mem_ball]
    change dist ((x, (c : ℂ) • k), t / (c : ℂ)) 0 < r_ode'
    rw [dist_zero_right]
    simp only [Prod.norm_def, norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    refine max_lt (max_lt (hx.trans hrloc_lt_rode') ?_) ?_
    · calc c * ‖k‖ < c * K := mul_lt_mul_of_pos_left hk hc_pos
        _ ≤ (r_ode' / (2 * K)) * K := mul_le_mul_of_nonneg_right hc_le_div hKpos.le
        _ = r_ode' / 2 := by field_simp
        _ < r_ode' := by linarith only [hr_ode'_pos]
    · exact (div_lt_div_of_pos_right ht hc_pos).trans (hTloc_div_c.trans_le (min_le_right _ _))
  have hmem_ball : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc →
      ((x, (c : ℂ) • k), t / (c : ℂ)) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_ode :=
    fun x k t hx hk ht => Metric.ball_subset_ball (min_le_left _ _) (hmem_ball' x k t hx hk ht)
  have hmem_sball : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc →
      ((x, (c : ℂ) • k), t / (c : ℂ)) ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r_sode :=
    fun x k t hx hk ht => Metric.ball_subset_ball (min_le_right _ _) (hmem_ball' x k t hx hk ht)
  have hP_diff : ∀ a b : Fin 4,
      DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b) (flowDom r_loc K T_loc) := by
    intro a b q hq
    let Lmap : (Point × Point × ℂ) →L[ℂ] ((Point × Point) × ℂ) :=
      ((ContinuousLinearMap.fst ℂ Point (Point × ℂ)).prod
        ((c : ℂ) • ((ContinuousLinearMap.fst ℂ Point ℂ).comp
          (ContinuousLinearMap.snd ℂ Point (Point × ℂ))))).prod
      ((c : ℂ)⁻¹ • ((ContinuousLinearMap.snd ℂ Point ℂ).comp
        (ContinuousLinearMap.snd ℂ Point (Point × ℂ))))
    have hmapEq : (fun p : Point × Point × ℂ => ((p.1, (c : ℂ) • p.2.1), p.2.2 / (c : ℂ))) = Lmap := by
      funext p; exact Prod.ext rfl (by simp [Lmap, div_eq_inv_mul])
    have hmap : DifferentiableAt ℂ (fun p : Point × Point × ℂ => ((p.1, (c : ℂ) • p.2.1), p.2.2 / (c : ℂ))) q := by
      rw [hmapEq]; exact Lmap.differentiableAt
    exact ((hG_an a b _ (hmem_ball q.1 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2)).differentiableAt.comp q hmap).differentiableWithinAt
  have hrep_c : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc →
      γ x ((c : ℂ) • k) (t / (c : ℂ)) = γ x k t ∧
      deriv (γ x ((c : ℂ) • k)) (t / (c : ℂ)) = (c : ℂ) • deriv (γ x k) t := by
    intro x k t hx hk ht'
    have hck : ‖(c : ℂ) • k‖ < K := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      calc c * ‖k‖ < c * K := mul_lt_mul_of_pos_left hk hc_pos
        _ ≤ (1 / 2) * K := mul_le_mul_of_nonneg_right hc_le_half hKpos.le
        _ < K := by linarith only [hKpos]
    have htc_T : ‖t / (c : ℂ)‖ < T := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact (div_lt_div_of_pos_right ht' hc_pos).trans (hTloc_div_c.trans_le (min_le_left _ _))
    have hγ0 : γ x k 0 = x := ((j6_hit_geo hHitData).2 x k (hx.trans_le hrloc_le_R) hk).1
    have hγd0 : deriv (γ x k) 0 = k := ((j6_hit_geo hHitData).2 x k (hx.trans_le hrloc_le_R) hk).2.1
    have hrep := h42rep gE γ ρ₀ R K T
      (fun y hy => ⟨(hgReg y hy).1, (hgReg y hy).2.2⟩)
      (j6_hit_geo hHitData) (j6_hit_stay hHitData)
      x k 0 (c : ℂ) (hx.trans_le hrloc_le_R) hk (by simpa only [norm_zero] using hT_pos)
      (by rw [hγ0]; exact hx.trans_le hrloc_le_R) (by rw [hγd0]; exact hck)
      (t / (c : ℂ)) htc_T (by rw [zero_add, mul_div_cancel₀ _ hc_ne]; exact ht'.trans_le hTloc_le_T)
    simpa only [hγ0, hγd0, zero_add, mul_div_cancel₀ _ hc_ne] using hrep
  have hP_ode : ∀ x k : Point, ‖x‖ < r_loc → ‖k‖ < K →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
        (fun t => j6EinsteinLTConn Λ gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
      ∀ t : ℂ, ‖t‖ < T_loc →
        j3PullbackTwoForm (P_LT x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
        j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra (Λ / 6)) =
          i3InfinityContra (Λ / 6) := by
    intro x k hx hk
    have hODE : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
        (fun t => j6EinsteinLTConn Λ gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) :=
      j6_scaled_ray_ode hTloc_pos hc_ne hG_init hG_ode (fun t ht' => hmem_ball x k t hx hk ht') (fun t ht' => by
        have hrep := hrep_c x k t hx hk ht'
        simp only [Γ, hrep.1, hrep.2]
        exact j6_einsteinLTConn_smul Λ gE F (γ x k t) (deriv (γ x k) t) (c : ℂ))
    refine ⟨hODE, ?_⟩
    let U_ray : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
      SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))
    let V_ray : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
      SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))
    let θ_ray : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
      i3SolderMat ((F (γ x k t))⁻¹.mulVec (deriv (γ x k) t))
    have hTF : ∀ t ∈ Metric.ball (0 : ℂ) T_loc,
        SpinConnectionAlgebra.TraceFree (U_ray t) ∧ SpinConnectionAlgebra.TraceFree (V_ray t) := by
      intro t ht
      have ht' : ‖t‖ < T_loc := by simpa only [Metric.mem_ball, dist_zero_right] using ht
      have hskew := j6_frameConn_eta_skew (Λ := Λ) hj2 (hγ_stay x k t hx hk ht') hgRegR hRadR (deriv (γ x k) t)
      exact ⟨hskew.2.1, hskew.2.2.1⟩
    have hInfInv := (hj2.2.2.2.1.1 Λ).2.2.2.2.2.2.2.2.2 (Metric.ball (0 : ℂ) T_loc)
      U_ray V_ray θ_ray (fun t => P_LT x k t) Metric.isOpen_ball (convex_ball 0 T_loc) hTF hODE
    intro t ht
    exact hInfInv.2 t (by simpa only [Metric.mem_ball, dist_zero_right] using ht)
  have hParSpin : ∀ (x k : Point) (κ₀ π₀ : Fin 2 → ℂ),
      ‖x‖ < r_loc → ‖k‖ < K → k = (F x).mulVec (spinCovector κ₀ π₀) →
      ∃ κ π : ℂ → Fin 2 → ℂ,
        J2IsSpinorParallelOn (Metric.ball (0 : ℂ) T_loc)
          (fun t => SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)))
          (fun t => SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))) κ π ∧
        κ 0 = κ₀ ∧ π 0 = π₀ ∧
        ∀ t ∈ Metric.ball (0 : ℂ) T_loc,
          (F (γ x k t))⁻¹.mulVec (deriv (γ x k) t) = spinCovector (κ t) (π t) := by
    intro x k κ₀ π₀ hx hk hk_eq
    have hPs_ode : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
        (fun t => i3Block4
          (SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))) 0 0
          (SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t))))
        (fun t => P_spin x k t) :=
      j6_scaled_ray_ode hTloc_pos hc_ne hGs_init hGs_ode (fun t ht' => hmem_sball x k t hx hk ht') (fun t ht' => by
        have hrep := hrep_c x k t hx hk ht'
        simp only [Γ_spin, hrep.1, hrep.2, j6_frameConn_smul]
        have hUa : SpinConnectionAlgebra.alpha ((c : ℂ) • j6FrameConn gE F (γ x k t) (deriv (γ x k) t)) =
            (c : ℂ) • SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)) := by
          ext p q; simp only [SpinConnectionAlgebra.alpha, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
        have hVa : SpinConnectionAlgebra.beta ((c : ℂ) • j6FrameConn gE F (γ x k t) (deriv (γ x k) t)) =
            (c : ℂ) • SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x k t) (deriv (γ x k) t)) := by
          ext p q; simp only [SpinConnectionAlgebra.beta, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
        rw [hUa, hVa]
        exact j6_smul_block4_diag (c : ℂ) _ _)
    exact j6_curved_parallel_spinors (Λ := Λ) hj2 κ₀ π₀ hTloc_pos hrloc_le_R hTloc_le_T
      hx hk hk_eq hgRegR hRadR hγAn (j6_hit_geo hHitData) (fun t ht' => hγ_stay x k t hx hk ht') hPs_ode
  have hHitLoc : IsHitFlowData gE F γ R r_loc K T_loc := by
    have hFamLoc := hFam r_loc T_loc hrloc_pos hrloc_le_R hTloc_le_T
    refine ⟨hrloc_pos, h3rloc, hrloc_lt_R, hKpos, hgRegR,
      hFamLoc.1, hFamLoc.2.1,
      fun d y z hy hz1 hz2 => hFamLoc.2.2.1 d y z hy hz1 hz2,
      hγ_stay,
      hγAn.mono (fun q hq => ⟨hq.1.trans_le hrloc_le_R, hq.2.1, hq.2.2.trans_le hTloc_le_T⟩),
      fun y hy => hFClose y (hy.trans_le hrloc_le_R),
      fun x k t hx hk ht => hγVel x k t (hx.trans_le hrloc_le_R) hk (ht.trans_le hTloc_le_T),
      fun p x k hx hk hkp t t' ht ht' =>
        j6_hit_uniq hHitData p x k (hx.trans_le hrloc_le_R) hk hkp t t'
          (ht.trans_le hTloc_le_T) (ht'.trans_le hTloc_le_T)⟩
  exact ⟨r_loc, T_loc, P_LT, hrloc_pos, hrloc_le_cap, hrloc_lt_R, h3rloc, hTloc_pos, hTloc_le_cap,
    hRadR, hgRegR, hHitLoc, hP_diff, hP_ode, hParSpin⟩

private theorem j6_curved_lt_cocycle_on
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (h42rep : T_4_2_flow_reparam)
    {Λ : ℂ} {gE : MetricField} (hEin : IsMarkedEinsteinGerm Λ gE)
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T r_cap T_cap : ℝ}
    (hRpos : 0 < R) (h3RT : 3 * R ≤ T) (hRρ : R < ρ₀) (hKpos : 0 < K)
    (hrcap : 0 < r_cap) (hTcap : 0 < T_cap)
    (hgReg : ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => gE x a b) y) ∧
      (∀ a b, gE y a b = gE y b a) ∧ (gE y).det ≠ 0)
    (hFam : ∀ r Tm : ℝ, 0 < r → r ≤ R → Tm ≤ T →
      IsRadialFrameOn gE r F ∧ IsGeodesicFlowOn gE r K Tm γ ∧
      (∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
        ‖(F y).mulVec (nullDir d z)‖ < K) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ₀))
    (hγAn : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T))
    (hFClose : ∀ y : Point, ‖y‖ < R → ∀ a b : Index,
      ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
      ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100)
    (hγVel : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
      metricPair (gE (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (gE x) k k)
    (hHitData : IsHitFlowData gE F γ ρ₀ R K T)
    (hTrans : ∀ r Tm : ℝ, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
      ∀ (ι : Type) (e : ι ≃ Bool × Bool),
        IsHitTransition F γ Tm r e (hitTransition F γ Tm r e) ∧
        ∀ φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ), IsHitTransition F γ Tm r e φ →
          IsHoloAtlas 5 (fun i => canonChart r (e i))
            (fun i j => hitOverlap F γ Tm r (e i) (e j)) φ) :
    ∃ (r Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ := hitTransition F γ Tm r e
      let U := fun i => canonChart r (e i)
      let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
      r ≤ min R r_cap ∧ Tm ≤ min T T_cap ∧
      IsHitFlowData gE F γ R r K Tm ∧
      IsRadialFrameOn gE R F ∧
      IsHitTransition F γ Tm r e φ ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom r K Tm)) ∧
      (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn Λ gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6)) ∧
      (∀ (x k : Point) (τ a : ℂ), ‖x‖ < r → ‖k‖ < K → ‖τ‖ < Tm →
        ‖γ x k τ‖ < r → ‖a • deriv (γ x k) τ‖ < K →
        (P_LT x k τ).det = 1 ∧
        ∀ s : ℂ, ‖s‖ < Tm → ‖τ + a * s‖ < Tm →
          P_LT (γ x k τ) (a • deriv (γ x k) τ) s * P_LT x k τ = P_LT x k (τ + a * s)) ∧
      J2IsDescendedLTBundleCocycle U O_hit φ T_LT := by
  rcases j6_curved_lt_ode_data hj2 h42rep hEin hRpos h3RT hRρ hKpos hrcap hTcap
      hgReg hFam hγAn hFClose hγVel hHitData with ⟨r_loc, T_loc, P_LT, hOde⟩
  have hrloc_pos := hOde.1
  have hrloc_le_cap := hOde.2.1
  have h3rloc := hOde.2.2.2.1
  have hTloc_le_cap := hOde.2.2.2.2.2.1
  have hRadR := hOde.2.2.2.2.2.2.1
  have hgRegR := hOde.2.2.2.2.2.2.2.1
  have hHitLoc := hOde.2.2.2.2.2.2.2.2.1
  have hP_diff := hOde.2.2.2.2.2.2.2.2.2.1
  have hP_ode := hOde.2.2.2.2.2.2.2.2.2.2.1
  have hrloc_le_R : r_loc ≤ R := hrloc_le_cap.trans (min_le_left _ _)
  have hTloc_le_T : T_loc ≤ T := hTloc_le_cap.trans (min_le_left _ _)
  clear h42rep hEin h3RT hRρ hrcap hTcap hgReg hFam hγAn hFClose hγVel hHitData hRpos hKpos
  have hA_prop : ∀ y : Point, ‖y‖ < R → ∀ v : Point,
      (j6EinsteinLTConn Λ gE F y v).trace = 0 ∧
      ∀ a : ℂ, j6EinsteinLTConn Λ gE F y (a • v) = a • j6EinsteinLTConn Λ gE F y v :=
    fun y hy v =>
      ⟨(j6_frameConn_eta_skew (Λ := Λ) hj2 hy hgRegR hRadR v).2.2.2.2,
       fun a => j6_einsteinLTConn_smul Λ gE F y v a⟩
  let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
  let φ := hitTransition F γ T_loc r_loc e
  have hTransLoc : IsHitTransition F γ T_loc r_loc e φ :=
    (hTrans r_loc T_loc hrloc_pos hrloc_le_R h3rloc hTloc_le_T (Bool × Bool) e).1
  have hJ2Desc := hj2.1.2.2.2.2 gE F γ R r_loc K T_loc r_loc T_loc (Bool × Bool) e φ
    (j6EinsteinLTConn Λ gE F) P_LT (fun _ => 1)
    hHitLoc hrloc_pos le_rfl h3rloc le_rfl hTransLoc hA_prop hP_diff
    (fun x k hx hk => (hP_ode x k hx hk).1)
    (fun _ _ => differentiableOn_const _)
    (fun _ _ => Matrix.det_one)
  exact ⟨r_loc, T_loc, P_LT, hrloc_le_cap, hTloc_le_cap, hHitLoc, hRadR, hTransLoc, hP_diff,
    hP_ode, hJ2Desc.1, hJ2Desc.2.1⟩

private theorem j6_curved_lt_bundle
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (h42hit : T_4_2_hit_atlas)
    (h42rep : T_4_2_flow_reparam)
    {Λ : ℂ} {gE : MetricField} (hEin : IsMarkedEinsteinGerm Λ gE) :
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (ρ₀ r K Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ := hitTransition F γ Tm r e
      let U := fun i => canonChart r (e i)
      let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
      IsHitFlowData gE F γ ρ₀ r K Tm ∧
      IsRadialFrameOn gE ρ₀ F ∧
      IsHitTransition F γ Tm r e φ ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom r K Tm)) ∧
      (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn Λ gE F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6)) ∧
      J2IsDescendedLTBundleCocycle U O_hit φ T_LT ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        let w' := φ i j w
        let κ_i := p1Spinor i.1 (w 3)
        let π_i := p1Spinor i.2 (w 4)
        let κ_j := p1Spinor j.1 (w' 3)
        let π_j := p1Spinor j.2 (w' 4)
        (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = hitSpeed F γ Tm e φ i j w ∧
          (T_LT i j w).mulVec (j2FlagVec π_i) = β • j2FlagVec π_j ∧
          Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹ = α • j2FlagCovec κ_j) ∧
        (Matrix.toLin' (T_LT i j w) '' (j2FlagLine π_i : Set (Fin 4 → ℂ)) =
          (j2FlagLine π_j : Set (Fin 4 → ℂ))) ∧
        (Matrix.toLin' (T_LT i j w) '' (j2FlagHyperplane κ_i : Set (Fin 4 → ℂ)) =
          (j2FlagHyperplane κ_j : Set (Fin 4 → ℂ))) ∧
        (Matrix.toLin' ((T_LT i j w)⁻¹).transpose '' (j2FlagAnnLine κ_i : Set (Fin 4 → ℂ)) =
          (j2FlagAnnLine κ_j : Set (Fin 4 → ℂ))) ∧
        j3PullbackTwoForm (T_LT i j w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
        j3PushforwardContraTwoForm (T_LT i j w) (i3InfinityContra (Λ / 6)) =
          i3InfinityContra (Λ / 6) ∧
        ∀ v : MPt,
          j2FlagLinePairing ((T_LT i j w).mulVec (j2FlagVec π_i))
            (Matrix.vecMul (j2FlagCovec κ_i) (T_LT i j w)⁻¹) v =
          (hitContactScale F γ Tm e φ i j w)⁻¹ * rayKodModel κ_j π_j v) ∧
      ∀ x : Point, ‖x‖ < r / 5 →
        let Ex : Bool → Bool → ℂ × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun a b z =>
          let br := skyBranch F γ Tm r x (a, b) z
          P_LT x ((F x).mulVec (nullDir (a, b) z)) br.2.2
        let ℓ_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          (Ex a b z).mulVec (j2SkyFlagLineSec a b z)
        let α_x : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ := fun a b z =>
          Matrix.vecMul (j2SkyFlagAnnSec a b z) (Ex a b z)⁻¹
        (∀ a b : Bool, ∀ z : ℂ × ℂ, ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let br := skyBranch F γ Tm r x (a, b) z
          let w := br.1
          let s_x := br.2.1
          let κ_w := p1Spinor a (w 3)
          let π_w := p1Spinor b (w 4)
          let μ := i3SolderMat (nullDir (a, b) z)
          (Ex a b z).det = 1 ∧
          ℓ_x a b z ≠ 0 ∧ α_x a b z ≠ 0 ∧ dotProduct (α_x a b z) (ℓ_x a b z) = 0 ∧
          (Matrix.toLin' (Ex a b z) '' (j2FlagLine (p1Spinor b z.2) : Set (Fin 4 → ℂ)) =
            (j2FlagLine π_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (Ex a b z) '' (j2FlagHyperplane (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagHyperplane κ_w : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' ((Ex a b z)⁻¹).transpose ''
              (j2FlagAnnLine (p1Spinor a z.1) : Set (Fin 4 → ℂ)) =
            (j2FlagAnnLine κ_w : Set (Fin 4 → ℂ))) ∧
          ℓ_x a b z ∈ j2FlagLine π_w ∧
          α_x a b z ∈ j2FlagAnnLine κ_w ∧
          j3PullbackTwoForm (Ex a b z) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (Ex a b z) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6) ∧
          (∀ v : MPt, j2FlagLinePairing (ℓ_x a b z) (α_x a b z) v =
            s_x * rayKodModel κ_w π_w v) ∧
          ∀ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
            Module.finrank ℂ (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂) = 2 ∧
            (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ : Set (Fin 4 → ℂ)) =
              (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm (Ex a b z)
                (j4PencilMat μ c₁ c₂))) : Set (Fin 4 → ℂ)) ∧
            j2FlagLine π_w ≤ j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ ∧
            j6TransportedPencilPlane (Ex a b z) μ c₁ c₂ ≤ j2FlagHyperplane κ_w) ∧
        (∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
          ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 → ‖z'.1‖ < 5 / 4 → ‖z'.2‖ < 5 / 4 →
          P1P1Same a b z a' b' z' →
          let w := (skyBranch F γ Tm r x (a, b) z).1
          w ∈ O_hit (a, b) (a', b') ∧
          T_LT (a, b) (a', b') w * Ex a b z = Ex a' b' z' ∧
          ∀ (μ : Matrix (Fin 2) (Fin 2) ℂ) (c₁ c₂ : ℂ),
            Submodule.map (Matrix.toLin' (T_LT (a, b) (a', b') w))
              (j6TransportedPencilPlane (Ex a b z) μ c₁ c₂) =
              j6TransportedPencilPlane (Ex a' b' z') μ c₁ c₂) ∧
        (∀ (b : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.1‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let w := (skyBranch F γ Tm r x (false, b) z).1
          (T_LT (false, b) (true, b) w).mulVec (ℓ_x false b z) = ℓ_x true b (z.1⁻¹, z.2) ∧
          Matrix.vecMul (α_x false b z) (T_LT (false, b) (true, b) w)⁻¹ =
            z.1 • α_x true b (z.1⁻¹, z.2)) ∧
        (∀ (a : Bool) (z : ℂ × ℂ), 4 / 5 < ‖z.2‖ → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
          let w := (skyBranch F γ Tm r x (a, false) z).1
          (T_LT (a, false) (a, true) w).mulVec (ℓ_x a false z) =
            z.2 • ℓ_x a true (z.1, z.2⁻¹) ∧
          Matrix.vecMul (α_x a false z) (T_LT (a, false) (a, true) w)⁻¹ =
            α_x a true (z.1, z.2⁻¹)) := by
  rcases h42hit Λ gE hEin with ⟨F, γ, ρ₀, R, K, T, h42⟩
  have hRpos := h42.1
  have h3RT := h42.2.1
  have hRρ := h42.2.2.1
  have hKpos := h42.2.2.2.1
  have hgReg := h42.2.2.2.2.1
  have hFam := h42.2.2.2.2.2.1
  have hγAn := h42.2.2.2.2.2.2.1
  have hFClose := h42.2.2.2.2.2.2.2.1
  have hγVel := h42.2.2.2.2.2.2.2.2.1
  have hSkyEx := h42.2.2.2.2.2.2.2.2.2.2.1
  have hHitData := h42.2.2.2.2.2.2.2.2.2.2.2.1
  have hTrans := h42.2.2.2.2.2.2.2.2.2.2.2.2
  have hTpos : 0 < T := by linarith only [hRpos, h3RT]
  rcases j6_curved_lt_ode_data hj2 h42rep hEin hRpos h3RT hRρ hKpos hRpos hTpos
      hgReg hFam hγAn hFClose hγVel hHitData with ⟨r_loc, T_loc, P_LT, hOde⟩
  have hrloc_pos := hOde.1
  have hrloc_le_cap := hOde.2.1
  have hrloc_lt_R := hOde.2.2.1
  have h3rloc := hOde.2.2.2.1
  have hTloc_le_cap := hOde.2.2.2.2.2.1
  have hRadR := hOde.2.2.2.2.2.2.1
  have hgRegR := hOde.2.2.2.2.2.2.2.1
  have hHitLoc := hOde.2.2.2.2.2.2.2.2.1
  have hP_diff := hOde.2.2.2.2.2.2.2.2.2.1
  have hP_ode := hOde.2.2.2.2.2.2.2.2.2.2.1
  have hParSpin := hOde.2.2.2.2.2.2.2.2.2.2.2
  have hrloc_le_R : r_loc ≤ R := hrloc_le_cap.trans (min_le_left _ _)
  have hTloc_le_T : T_loc ≤ T := hTloc_le_cap.trans (min_le_left _ _)
  clear h42hit h42rep hEin h3RT hRρ hgReg hFam hγAn hFClose hγVel hHitData hRpos hKpos hTpos
  have hA_prop : ∀ y : Point, ‖y‖ < R → ∀ v : Point,
      (j6EinsteinLTConn Λ gE F y v).trace = 0 ∧
      ∀ a : ℂ, j6EinsteinLTConn Λ gE F y (a • v) = a • j6EinsteinLTConn Λ gE F y v :=
    fun y hy v =>
      ⟨(j6_frameConn_eta_skew (Λ := Λ) hj2 hy hgRegR hRadR v).2.2.2.2,
       fun a => j6_einsteinLTConn_smul Λ gE F y v a⟩
  let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
  let φ := hitTransition F γ T_loc r_loc e
  have hTransLoc : IsHitTransition F γ T_loc r_loc e φ :=
    (hTrans r_loc T_loc hrloc_pos hrloc_le_R h3rloc hTloc_le_T (Bool × Bool) e).1
  have hJ2Desc := hj2.1.2.2.2.2 gE F γ R r_loc K T_loc r_loc T_loc (Bool × Bool) e φ
    (j6EinsteinLTConn Λ gE F) P_LT (fun _ => 1)
    hHitLoc hrloc_pos le_rfl h3rloc le_rfl hTransLoc hA_prop hP_diff
    (fun x k hx hk => (hP_ode x k hx hk).1)
    (fun _ _ => differentiableOn_const _)
    (fun _ _ => Matrix.det_one)
  have h1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := by
    apply Matrix.inv_eq_right_inv; simp only [Matrix.mul_one]
  refine ⟨F, γ, R, r_loc, K, T_loc, P_LT, hHitLoc, hRadR, hTransLoc, hP_diff,
    hP_ode, hJ2Desc.2.1, ?_, ?_⟩
  · intro i j w hw
    have hyi : ‖hitBase i w‖ < r_loc := hw.1.1
    have hki : ‖canonDir F i w‖ < K := j6_hit_kbound hHitLoc i (hitBase i w) (hitDir w) hyi hw.1.2.1 hw.1.2.2
    have hTrW := hTransLoc i j w hw
    rcases hTrW.2 with ⟨s, τ, hHitAt, hUniqHit⟩
    have hτ_eq : hitTime F γ T_loc e φ i j w = τ := by
      have hspec : ∃ s' : ℂ, canonHitAt F γ T_loc (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s'
          (hitTime F γ T_loc e φ i j w) :=
        Classical.epsilon_spec (p := fun t => ∃ s' : ℂ,
          canonHitAt F γ T_loc (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s' t) ⟨τ, s, hHitAt⟩
      rcases hspec with ⟨s', hs'⟩
      exact (hUniqHit (φ i j w) s' _ hTrW.1 hs').2
    have hspec_s : canonHitAt F γ T_loc (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
        (hitSpeed F γ T_loc e φ i j w) τ := by
      have hsp : ∃ τ' : ℂ, canonHitAt F γ T_loc (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w)
          (hitSpeed F γ T_loc e φ i j w) τ' :=
        Classical.epsilon_spec (p := fun s' : ℂ => ∃ τ' : ℂ,
          canonHitAt F γ T_loc (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s' τ') ⟨s, τ, hHitAt⟩
      rcases hsp with ⟨τ', hτ'⟩
      have hτ'_eq : τ' = τ := (hUniqHit (φ i j w) _ τ' hTrW.1 hτ').2
      rwa [hτ'_eq] at hτ'
    dsimp only [e, Equiv.refl_apply] at hTrW hHitAt hspec_s
    have hs_eq : hitSpeed F γ T_loc e φ i j w = s := by
      have hv_eq : hitSpeed F γ T_loc e φ i j w • canonDir F j (φ i j w) = s • canonDir F j (φ i j w) :=
        hspec_s.2.2.symm.trans hHitAt.2.2
      have hk_ne : canonDir F j (φ i j w) ≠ 0 := by
        intro h0
        have hFdet := j6_frame_det_ne_zero (hRadR.2 _ (by simpa only [Metric.mem_ball, dist_zero_right] using hTrW.1.1.trans hrloc_lt_R)).2.1
        have hnd : nullDir j (hitDir (φ i j w)) = 0 := by
          have h1 := congrArg (F (hitBase j (φ i j w)))⁻¹.mulVec h0
          rw [canonDir, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hFdet),
            Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        exact (j6_nullDir_nonzero_null j.1 j.2 (hitDir (φ i j w))).1 hnd
      exact smul_left_injective ℂ hk_ne hv_eq
    have hki_eq : canonDir F i w = (F (hitBase i w)).mulVec (spinCovector (p1Spinor i.1 (w 3)) (p1Spinor i.2 (w 4))) := rfl
    rcases hParSpin (hitBase i w) (canonDir F i w) (p1Spinor i.1 (w 3)) (p1Spinor i.2 (w 4))
        hyi hki hki_eq with ⟨κ, π, hPar, hκ0, hπ0, hvF_eq⟩
    have hτ_ball : hitTime F γ T_loc e φ i j w ∈ Metric.ball (0 : ℂ) T_loc := by
      rw [hτ_eq]; simpa only [Metric.mem_ball, dist_zero_right] using hHitAt.1
    have hNullTau : j2NullSolder (κ (hitTime F γ T_loc e φ i j w)) (π (hitTime F γ T_loc e φ i j w)) =
        hitSpeed F γ T_loc e φ i j w • j2NullSolder (p1Spinor j.1 (φ i j w 3)) (p1Spinor j.2 (φ i j w 4)) := by
      have hv := hvF_eq _ hτ_ball
      rw [hτ_eq, hHitAt.2.1, hHitAt.2.2, canonDir, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at hv
      have hFdet := j6_frame_det_ne_zero (hRadR.2 _ (by simpa only [Metric.mem_ball, dist_zero_right] using hTrW.1.1.trans hrloc_lt_R)).2.1
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hFdet), Matrix.one_mulVec] at hv
      rw [hτ_eq, hs_eq]
      ext a b
      have hab := congrFun hv (a, b)
      simpa only [j2NullSolder, spinCovector, nullDir, hitDir, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] using hab.symm
    have hODE_match : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
        (fun t => i3FullLTConn (Λ / 6)
          (SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ (hitBase i w) (canonDir F i w) t) (deriv (γ (hitBase i w) (canonDir F i w)) t)))
          (SpinConnectionAlgebra.beta (j6FrameConn gE F (γ (hitBase i w) (canonDir F i w) t) (deriv (γ (hitBase i w) (canonDir F i w)) t)))
          (j2NullSolder (κ t) (π t)))
        (fun t => (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ * P_LT (hitBase i w) (canonDir F i w) t * 1) := by
      have hO := (hP_ode (hitBase i w) (canonDir F i w) hyi hki).1
      refine ⟨hO.1, by simp only [hO.2.1, h1inv, Matrix.mul_one], fun t ht a b => ?_⟩
      have hv := hvF_eq t ht
      have hsol : i3SolderMat ((F (γ (hitBase i w) (canonDir F i w) t))⁻¹.mulVec
          (deriv (γ (hitBase i w) (canonDir F i w)) t)) = j2NullSolder (κ t) (π t) := by
        rw [hv]; rfl
      simpa only [j6EinsteinLTConn, hsol, h1inv, Matrix.one_mul, Matrix.mul_one] using hO.2.2 t ht a b
    exact hJ2Desc.2.2.2.1 i j w hw (Metric.ball (0 : ℂ) T_loc) (Λ / 6) _ _ κ π
      Metric.isOpen_ball (convex_ball 0 T_loc) hτ_ball hPar hκ0 hπ0 hNullTau hODE_match
  · intro x hx
    have hSkyX := hJ2Desc.2.2.1 x hx
    have hEx_simp : ∀ (a b : Bool) (z : ℂ × ℂ),
        ((1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ *
          P_LT x ((F x).mulVec (nullDir (a, b) z)) (skyBranch F γ T_loc r_loc x (a, b) z).2.2 * 1) =
        P_LT x ((F x).mulVec (nullDir (a, b) z)) (skyBranch F γ T_loc r_loc x (a, b) z).2.2 := by
      intro a b z; simp only [h1inv, Matrix.one_mul, Matrix.mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b z hz1 hz2
      have h1 := (hSkyX.1 a b).2 z hz1 hz2
      simp only [hEx_simp] at h1
      have hnd := j6_nullDir_nonzero_null a b z
      have hx_r : ‖x‖ < r_loc := j6_lt_of_lt_div_five hrloc_pos hx
      have hk_x : ‖(F x).mulVec (nullDir (a, b) z)‖ < K :=
        j6_hit_kbound hHitLoc (a, b) x z hx_r (by linarith only [hz1]) (by linarith only [hz2])
      have hbr_spec : skyHits F γ T_loc r_loc x (a, b) z
          (skyBranch F γ T_loc r_loc x (a, b) z).1
          (skyBranch F γ T_loc r_loc x (a, b) z).2.1
          (skyBranch F γ T_loc r_loc x (a, b) z).2.2 := by
        rcases hSkyEx with ⟨hw, hs, hτ, _, hSkyHits⟩
        exact Classical.epsilon_spec (p := fun p : (Fin 5 → ℂ) × ℂ × ℂ =>
          skyHits F γ T_loc r_loc x (a, b) z p.1 p.2.1 p.2.2)
          ⟨(hw (a, b) x z, hs (a, b) x z, hτ (a, b) x z),
            hSkyHits r_loc T_loc hrloc_pos hrloc_le_R h3rloc hTloc_le_T x (a, b) z hx hz1 hz2⟩
      have hkx_eq : (F x).mulVec (nullDir (a, b) z) =
          (F x).mulVec (spinCovector (p1Spinor a z.1) (p1Spinor b z.2)) := rfl
      rcases hParSpin x ((F x).mulVec (nullDir (a, b) z)) (p1Spinor a z.1) (p1Spinor b z.2)
          hx_r hk_x hkx_eq with ⟨κ, π, hPar, hκ0, hπ0, hvF_eq⟩
      have hτx_ball : (skyBranch F γ T_loc r_loc x (a, b) z).2.2 ∈ Metric.ball (0 : ℂ) T_loc := by
        simpa only [Metric.mem_ball, dist_zero_right] using hbr_spec.2.2.1
      have hNullTau : j2NullSolder (κ (skyBranch F γ T_loc r_loc x (a, b) z).2.2)
            (π (skyBranch F γ T_loc r_loc x (a, b) z).2.2) =
          (skyBranch F γ T_loc r_loc x (a, b) z).2.1 •
            j2NullSolder (p1Spinor a ((skyBranch F γ T_loc r_loc x (a, b) z).1 3))
              (p1Spinor b ((skyBranch F γ T_loc r_loc x (a, b) z).1 4)) := by
        have hv := hvF_eq _ hτx_ball
        rw [hbr_spec.2.2.2.1, hbr_spec.2.2.2.2, canonDir, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at hv
        have hFdet := j6_frame_det_ne_zero (hRadR.2 _ (by simpa only [Metric.mem_ball, dist_zero_right] using hbr_spec.1.1.trans hrloc_lt_R)).2.1
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hFdet), Matrix.one_mulVec] at hv
        ext p q
        have hpq := congrFun hv (p, q)
        simpa only [j2NullSolder, spinCovector, nullDir, hitDir, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] using hpq.symm
      have hODE_match : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T_loc)
          (fun t => i3FullLTConn (Λ / 6)
            (SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x ((F x).mulVec (nullDir (a, b) z)) t)
              (deriv (γ x ((F x).mulVec (nullDir (a, b) z))) t)))
            (SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x ((F x).mulVec (nullDir (a, b) z)) t)
              (deriv (γ x ((F x).mulVec (nullDir (a, b) z))) t)))
            (j2NullSolder (κ t) (π t)))
          (fun t => (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ * P_LT x ((F x).mulVec (nullDir (a, b) z)) t * 1) := by
        have hO := (hP_ode x ((F x).mulVec (nullDir (a, b) z)) hx_r hk_x).1
        refine ⟨hO.1, by simp only [hO.2.1, h1inv, Matrix.mul_one], fun t ht p q => ?_⟩
        have hv := hvF_eq t ht
        have hsol : i3SolderMat ((F (γ x ((F x).mulVec (nullDir (a, b) z)) t))⁻¹.mulVec
            (deriv (γ x ((F x).mulVec (nullDir (a, b) z))) t)) = j2NullSolder (κ t) (π t) := by
          rw [hv]; rfl
        simpa only [j6EinsteinLTConn, hsol, h1inv, Matrix.one_mul, Matrix.mul_one] using hO.2.2 t ht p q
      have hSkyFlag := hJ2Desc.2.2.2.2 x a b z hx hz1 hz2 (Metric.ball (0 : ℂ) T_loc) (Λ / 6) _ _ κ π
        Metric.isOpen_ball (convex_ball 0 T_loc) hτx_ball hPar hκ0 hπ0 hNullTau hODE_match
      simp only [hEx_simp] at hSkyFlag
      have hπ_ne : p1Spinor b z.2 ≠ 0 := by
        intro h0; have h := congrFun h0 (p1Hat b); simp only [p1Spinor, ↓reduceIte, Pi.zero_apply, one_ne_zero] at h
      refine ⟨h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
        hSkyFlag.1, hSkyFlag.2.1, hSkyFlag.2.2.1, hSkyFlag.2.2.2.1, hSkyFlag.2.2.2.2.1,
        hSkyFlag.2.2.2.2.2.1, hSkyFlag.2.2.2.2.2.2.1, hSkyFlag.2.2.2.2.2.2.2, fun c₁ c₂ hc => ?_⟩
      have hPb := j6_part2_pencil_basic hj4 _ (nullDir (a, b) z) c₁ c₂ h1.1 hnd.1 hnd.2 hc
      have hSand := j6_pencil_flag_sandwich (p1Spinor a z.1) (p1Spinor b z.2) hπ_ne c₁ c₂ hc
      have hSolEq : i3SolderMat (nullDir (a, b) z) = j2NullSolder (p1Spinor a z.1) (p1Spinor b z.2) := rfl
      refine ⟨hPb.1, hPb.2.1, ?_, ?_⟩
      · intro v hv
        have hv' : v ∈ (Matrix.toLin' (P_LT x ((F x).mulVec (nullDir (a, b) z))
            (skyBranch F γ T_loc r_loc x (a, b) z).2.2) '' (j2FlagLine (p1Spinor b z.2) : Set (Fin 4 → ℂ))) := by
          rw [hSkyFlag.1]; exact hv
        rcases hv' with ⟨u, hu, rfl⟩
        exact ⟨u, hSolEq ▸ hSand.1 hu, rfl⟩
      · intro v hv
        rcases hv with ⟨u, hu, rfl⟩
        have hu' : u ∈ (j2FlagHyperplane (p1Spinor a z.1) : Set (Fin 4 → ℂ)) := hSand.2 (hSolEq ▸ hu)
        have hmem : Matrix.toLin' (P_LT x ((F x).mulVec (nullDir (a, b) z))
            (skyBranch F γ T_loc r_loc x (a, b) z).2.2) u ∈
            (Matrix.toLin' (P_LT x ((F x).mulVec (nullDir (a, b) z))
              (skyBranch F γ T_loc r_loc x (a, b) z).2.2) ''
              (j2FlagHyperplane (p1Spinor a z.1) : Set (Fin 4 → ℂ))) := ⟨u, hu', rfl⟩
        rw [hSkyFlag.2.1] at hmem
        exact hmem
    · intro a b a' b' z z' hz1 hz2 hz1' hz2' hsame
      have h2 := hSkyX.2.1 a b a' b' z z' hz1 hz2 hz1' hz2' hsame
      simp only [hEx_simp, e, φ, Equiv.refl_apply, Equiv.refl_symm] at h2
      refine ⟨h2.1, h2.2.2.1, fun μ c₁ c₂ => ?_⟩
      unfold j6TransportedPencilPlane
      rw [← Submodule.map_comp, ← Matrix.toLin'_mul, h2.2.2.1]
    · intro b z hz0 hz1 hz2
      have h3 := hSkyX.2.2.1 b z hz0 hz1 hz2
      simpa only [hEx_simp, e, φ, Equiv.refl_apply, Equiv.refl_symm] using h3
    · intro a z hz0 hz1 hz2
      have h4 := hSkyX.2.2.2 a z hz0 hz1 hz2
      simpa only [hEx_simp, e, φ, Equiv.refl_apply, Equiv.refl_symm] using h4

private theorem j6_skyCovering_of_direct_quant {Λ : ℂ} {n : ℕ}
    {Q_C : IndependentOperatorTuple (Fin n)}
    (hQ : IsIndependentOperatorObjectV2 Λ Q_C)
    {keep : MPt → Fin n → H3ModQ → Prop}
    (hkeep : keep = fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_C.modDom 0 i)
    (A_Q : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n) (fun _ : MPt => Q_C)
      (fun _ => (0 : MPt)) keep)
    (hidx : ∀ i, A_Q.index i = i ∧ A_Q.X i = univ ∧ A_Q.V i = {q | keep 0 i q})
    (hstd : ∀ i s, A_Q.standard i s = id)
    (hflat : ∀ s, A_Q.flat s ((false, false), false) f1CalibratedConePt = Q_C.coneFrame 0) :
    J6SkyCoveringRootAtlas Q_C (fun _ => (0 : MPt)) A_Q := by
  refine ⟨rfl, ?_, ?_, hflat 0⟩
  · intro a _ W _ _
    refine ⟨fun v hv => by simpa [hstd a 0] using hv,
      fun b v _ => by
        rw [hstd a 0]
        intro d pt _; rfl⟩
  · intro a b q
    rcases hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨W, hW_nhds, _, hModAt, _⟩
    have hAt0 := hModAt 0 (mem_of_mem_nhds hW_nhds)
    rcases hAt0.2.2.2.1 a b q with ⟨i, h1, h2, hIn⟩
    refine ⟨i, by simp [(hidx i).2.1], ?_⟩
    rw [(hidx i).1]
    refine ⟨h1, h2, ?_⟩
    rw [(hidx i).2.2, hkeep]
    exact (hAt0.2.1 i (p1p1Coord (a, b) (Q_C.modPatch i) q) 1).2 ⟨one_ne_zero, hIn⟩

private theorem j6_direct_quant_recovers_same
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h57rec : T_5_7_affine_recognition_v1)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {g₁ : MetricField} {h : CalibratedAffineHom ι κ}
    (hC₁ : IsCalibratedAffineObject Λ C₁) (hC₂ : IsCalibratedAffineObject Λ C₂)
    (hRec₁ : CalibratedAffineRecovers C₁ g₁)
    (hh : IsCalibratedAffineComparison C₁ C₂ h) (hbase : h.base =ᶠ[𝓝 (0 : MPt)] id) :
    CalibratedAffineRecovers C₂ g₁ := by
  rcases hi3b.1.2.2.1 Λ κ C₂ hC₂ with ⟨g₂, hRec₂, _, _, _⟩
  have hIso := (h57rec.2.2.1 Λ ι κ C₁ C₂ hC₁ hC₂ g₁ g₂ hRec₁ hRec₂).1 h hh
  have hgEq : g₁ =ᶠ[𝓝 (0 : Point)] g₂ := j6_metric_germ_eq_of_fixed_mark_id hIso hbase
  exact j6_calibratedAffineRecovers_congr hRec₂ hgEq.symm

private theorem j6_output_congr_metric
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (_hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h42hit : T_4_2_hit_atlas)
    (h42rep : T_4_2_flow_reparam)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {gE : MetricField}
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (hRec : CalibratedAffineRecovers (opToCalibratedAffine O) gE)
    (hEin : IsMarkedEinsteinGerm Λ gE) :
    J6SimultaneousOutputDiagram Λ O gE := by
  have hI2 : I2IsAdmittedProjectiveInfinity Λ (i2OfOperator O) ∧ I2IsCompactPointObject O :=
    hi3b.1.1 Λ ι O hO
  have hAss : J3ActualOpAssociators O := (hj2.2.2.2.2.2.1.2.2.2.1 Λ ι O hO).1
  have hCal : IsCalibratedAffineObject Λ (opToCalibratedAffine O) := hI2.1.2
  rcases hi3b.1.2.2.1 Λ ι (opToCalibratedAffine O) hCal with ⟨g0, hg0⟩
  have hUniq0 := hg0.2.1
  have hOmg0 := hg0.2.2.2
  have hgEq : gE =ᶠ[𝓝 (0 : Point)] g0 := hUniq0 gE hRec
  have hUniq : ∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O) g' →
      g' =ᶠ[𝓝 (0 : Point)] gE := fun g' hg' => (hUniq0 g' hg').trans hgEq.symm
  have hLam0 : normalProlongationLambda gE (fun _ => 1) 0 = Λ := hCal.2.2.2.2.2.2.2.2.2.2 gE hRec
  have hInf := hj2.2.2.2.1.1 Λ
  have hJet := hj2.2.2.2.1.2.2.2
  have hJ4Cal := hj4.2.2.2.2.2.2.2.1 Λ ι (opToCalibratedAffine O) hCal
  refine ⟨hO, hI2.1, hI2.2, hAss, hRec, hUniq, hEin, hLam0, ?_, ?_,
    j6_curved_lt_bundle hj2 hj4 h42hit h42rep hEin,
    ?_, ?_, hJ4Cal.2.2.1⟩
  · intro ω hω hω0
    have hOmg := hOmg0 ω hω hω0
    have hI3_0 := hOmg.1
    have hTF_0 := hOmg.2.1
    have hResc_0 := hOmg.2.2.2.1
    have hScale_0 := hOmg.2.2.2.2
    have hgAux_eq : normalRescaledMetric gE ω =ᶠ[𝓝 (0 : Point)] normalRescaledMetric g0 ω :=
      hgEq.mono fun x hx => by simp only [normalRescaledMetric, hx]
    have hI_eq : normalProlongationI (normalRescaledMetric gE ω) ω =ᶠ[𝓝 (0 : Point)]
        normalProlongationI (normalRescaledMetric g0 ω) ω := by
      filter_upwards [hgAux_eq.eventually_nhds] with x hx
      have hgrad : normalGradient (normalRescaledMetric gE ω) ω x =
          normalGradient (normalRescaledMetric g0 ω) ω x := by
        simp only [normalGradient, hx.self_of_nhds]
      have hlap := j6_normalLaplacian_congr (ω := ω) hx
      have htr : normalSchoutenTrace (normalRescaledMetric gE ω) x =
          normalSchoutenTrace (normalRescaledMetric g0 ω) x := by
        simp only [normalSchoutenTrace, normalSchoutenSharp, hx.self_of_nhds,
          j6_normalSchouten_congr hx]
      simp only [normalProlongationI, normalProlongationRho, hgrad, hlap, htr]
    have hD_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ v : Point,
        j1NormalTractorDefect (normalRescaledMetric gE ω) ω x v = 0 := by
      filter_upwards [hgAux_eq.eventually_nhds, hI_eq.eventually_nhds,
        hI3_0.2.2.2.2.2.2.2.2.2.1] with x hgx hIx hD0 v
      have hsch := j6_normalSchouten_congr hgx
      have h0 : (fun y => normalProlongationI (normalRescaledMetric gE ω) ω y 0) =ᶠ[𝓝 x]
          (fun y => normalProlongationI (normalRescaledMetric g0 ω) ω y 0) :=
        hIx.mono fun y hy => congrFun hy 0
      have hmu : (fun y => trMu (normalProlongationI (normalRescaledMetric gE ω) ω y)) =ᶠ[𝓝 x]
          (fun y => trMu (normalProlongationI (normalRescaledMetric g0 ω) ω y)) :=
        hIx.mono fun y hy => congrArg trMu hy
      have h5 : (fun y => normalProlongationI (normalRescaledMetric gE ω) ω y 5) =ᶠ[𝓝 x]
          (fun y => normalProlongationI (normalRescaledMetric g0 ω) ω y 5) :=
        hIx.mono fun y hy => congrFun hy 5
      have hchr : christoffelAction (normalRescaledMetric gE ω) x v
          (trMu (normalProlongationI (normalRescaledMetric g0 ω) ω x)) =
          christoffelAction (normalRescaledMetric g0 ω) x v
            (trMu (normalProlongationI (normalRescaledMetric g0 ω) ω x)) := by
        funext m
        simp only [christoffelAction, j6_connection_congr hgx]
      have hEqD : normalTractorD (normalRescaledMetric gE ω)
          (normalProlongationI (normalRescaledMetric gE ω) ω) x v =
          normalTractorD (normalRescaledMetric g0 ω)
            (normalProlongationI (normalRescaledMetric g0 ω) ω) x v := by
        simp only [normalTractorD, normalCovariantDerivative, normalSchoutenSharp,
          hgx.self_of_nhds, hIx.self_of_nhds, h0.fderiv_eq, hmu.fderiv_eq, h5.fderiv_eq, hsch, hchr]
      exact hEqD.trans (hD0 v)
    have hI3 : I3IsCalibratedParallelNormalTractor Λ (normalRescaledMetric gE ω)
        (normalProlongationI (normalRescaledMetric gE ω) ω) O.e0 O.beta0 := by
      refine ⟨fun i j => (hI3_0.1 i j).congr (hgAux_eq.mono fun y hy => by simp [hy]),
        ?_, by rw [hgAux_eq.self_of_nhds]; exact hI3_0.2.2.1,
        hI3_0.2.2.2.1, hI3_0.2.2.2.2.1, hI3_0.2.2.2.2.2.1,
        by rw [hgAux_eq.self_of_nhds]; exact hI3_0.2.2.2.2.2.2.1,
        hI3_0.2.2.2.2.2.2.2.1.congr hI_eq.symm,
        by rw [hI_eq.self_of_nhds]; exact hI3_0.2.2.2.2.2.2.2.2.1,
        hD_ev, ?_⟩
      · filter_upwards [hgAux_eq, hI3_0.2.1] with y hy hsy i j
        rw [hy]; exact hsy i j
      · filter_upwards [hgAux_eq, hI_eq, hI3_0.2.2.2.2.2.2.2.2.2.2] with x hgx hIx hn
        rw [hgx, hIx]; exact hn
    have hResc_ev : normalRescaledMetric (normalRescaledMetric gE ω)
        (fun y => (normalProlongationI (normalRescaledMetric gE ω) ω y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE := by
      filter_upwards [hgAux_eq, hI_eq, hResc_0, hgEq] with x hgx hIx hr hge
      change ((normalProlongationI (normalRescaledMetric gE ω) ω x 0)⁻¹ ^ 2) •
          normalRescaledMetric gE ω x = gE x
      rw [hIx, hgx, hge]
      exact hr
    have hTF_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b : Index,
        j1TraceFreeHessSchouten (normalRescaledMetric gE ω) ω x a b = 0 := by
      filter_upwards [hgAux_eq.eventually_nhds, hTF_0] with x hgx htf a b
      have hsch := j6_normalSchouten_congr hgx
      have hlap := j6_normalLaplacian_congr (ω := ω) hgx
      have hhess : normalHessian (normalRescaledMetric gE ω) ω x a b =
          normalHessian (normalRescaledMetric g0 ω) ω x a b := by
        simp only [normalHessian, j6_connection_congr hgx]
      have htr : normalSchoutenTrace (normalRescaledMetric gE ω) x =
          normalSchoutenTrace (normalRescaledMetric g0 ω) x := by
        simp only [normalSchoutenTrace, normalSchoutenSharp, hgx.self_of_nhds, hsch]
      have hEqTF : normalTraceFreeHessianSchouten (normalRescaledMetric gE ω) ω x a b =
          normalTraceFreeHessianSchouten (normalRescaledMetric g0 ω) ω x a b := by
        simp only [normalTraceFreeHessianSchouten, hhess, hsch, hlap, htr, hgx.self_of_nhds]
      exact hEqTF.trans (htf a b)
    have hScale_ev : ∀ᶠ x in 𝓝 (0 : Point),
        normalTractorScaleChange (normalRescaledMetric gE ω)
          (fun y => (normalProlongationI (normalRescaledMetric gE ω) ω y 0)⁻¹) x
          (normalProlongationI (normalRescaledMetric gE ω) ω x) = trI Λ := by
      filter_upwards [hgAux_eq, hI_eq.eventually_nhds, hScale_0] with x hgx hIx hsc
      have hf : (fun y => (normalProlongationI (normalRescaledMetric gE ω) ω y 0)⁻¹) =ᶠ[𝓝 x]
          (fun y => (normalProlongationI (normalRescaledMetric g0 ω) ω y 0)⁻¹) :=
        hIx.mono fun y hy => by simp [hy]
      have hsc_eq : normalTractorScaleChange (normalRescaledMetric gE ω)
          (fun y => (normalProlongationI (normalRescaledMetric gE ω) ω y 0)⁻¹) x
          (normalProlongationI (normalRescaledMetric gE ω) ω x) =
          normalTractorScaleChange (normalRescaledMetric g0 ω)
            (fun y => (normalProlongationI (normalRescaledMetric g0 ω) ω y 0)⁻¹) x
            (normalProlongationI (normalRescaledMetric g0 ω) ω x) := by
        simp only [normalTractorScaleChange, normalScaleUpsilon, normalGradient,
          hgx, hIx.self_of_nhds, hf.fderiv_eq]
      exact hsc_eq.trans hsc
    have hω0_ne : ω 0 ≠ 0 := by rw [hω0]; exact hCal.2.2.2.2.2.1
    have hSky_ev := j6_sky_null_parallel_all hi3b h57d (opToCalibratedAffine O)
      hCal.1 hCal.2.2.2.1 hCal.2.2.2.2.1 hCal.2.2.2.2.2.2.2.2.1 hRec hω hω0_ne
    refine ⟨hI3, hResc_ev, ?_, ?_⟩
    · filter_upwards [hD_ev, hTF_ev, hSky_ev, hScale_ev] with x hxD hxTF hxSky hxSc
      refine ⟨hxD, hxTF, hxSky, hxSc, ?_⟩
      rw [hxSc]
      exact hInf.1
    · intro η Dom hDom hη
      have hJ4g := hj4.2.2.2.2.1 (normalRescaledMetric gE ω) ω η Dom hDom hη
      refine ⟨hJ4g.1, ?_⟩
      intro hPar
      have hLam := hJ4g.2 hPar
      have hSol0 := (hj4.2.1.1 _ Dom).1 _ hLam
      have hEqDom : Set.EqOn (fun t =>
            (![trFormAt (normalRescaledMetric gE ω (η t))
                (normalProlongationI (normalRescaledMetric gE ω) ω (η t)) trX,
              trFormAt (normalRescaledMetric gE ω (η t))
                (normalProlongationI (normalRescaledMetric gE ω) ω (η t)) (trTheta (deriv η t))] : Fin 2 → ℂ) 0)
          (fun t => ω (η t)) Dom := fun t ht => (hJ4g.1 t ht).1
      have hSol : IsRayOpticalSolution
          (fun t => metricPair (normalSchouten (normalRescaledMetric gE ω) (η t)) (deriv η t) (deriv η t))
          Dom (fun t => ω (η t)) := by
        refine ⟨hDom, hSol0.1.2.1.congr hEqDom.symm, fun u hu => ?_⟩
        have hEv : (fun t => (![trFormAt (normalRescaledMetric gE ω (η t))
              (normalProlongationI (normalRescaledMetric gE ω) ω (η t)) trX,
            trFormAt (normalRescaledMetric gE ω (η t))
              (normalProlongationI (normalRescaledMetric gE ω) ω (η t)) (trTheta (deriv η t))] : Fin 2 → ℂ) 0) =ᶠ[𝓝 u]
            fun t => ω (η t) := Filter.eventually_of_mem (hDom.mem_nhds hu) hEqDom
        have h2 : iteratedDeriv 2 (fun t => ω (η t)) u =
            iteratedDeriv 2 (fun t => (![trFormAt (normalRescaledMetric gE ω (η t))
              (normalProlongationI (normalRescaledMetric gE ω) ω (η t)) trX,
            trFormAt (normalRescaledMetric gE ω (η t))
              (normalProlongationI (normalRescaledMetric gE ω) ω (η t)) (trTheta (deriv η t))] : Fin 2 → ℂ) 0) u :=
          (hEv.symm).iteratedDeriv_eq 2
        rw [h2, ← hEqDom hu]
        exact hSol0.1.2.2 u hu
      refine ⟨hLam, hSol, fun t ht => ?_⟩
      have hEv : (fun s => (![trFormAt (normalRescaledMetric gE ω (η s))
            (normalProlongationI (normalRescaledMetric gE ω) ω (η s)) trX,
          trFormAt (normalRescaledMetric gE ω (η s))
            (normalProlongationI (normalRescaledMetric gE ω) ω (η s)) (trTheta (deriv η s))] : Fin 2 → ℂ) 0) =ᶠ[𝓝 t]
          fun s => ω (η s) := Filter.eventually_of_mem (hDom.mem_nhds ht) hEqDom
      have hJetEq : opticalCauchyJet (fun s => ω (η s)) t =
          opticalCauchyJet (fun s => (![trFormAt (normalRescaledMetric gE ω (η s))
            (normalProlongationI (normalRescaledMetric gE ω) ω (η s)) trX,
          trFormAt (normalRescaledMetric gE ω (η s))
            (normalProlongationI (normalRescaledMetric gE ω) ω (η s)) (trTheta (deriv η s))] : Fin 2 → ℂ) 0) t := by
        unfold opticalCauchyJet
        rw [hEqDom ht, hEv.symm.deriv_eq]
      exact hJetEq.trans (hSol0.2 t ht).2
  · refine ⟨rfl, rfl, hInf.2.1, hInf.2.2.2.1,
      fun hne => ⟨(hInf.2.2.2.2.2.2.1 hne).2.1, (hInf.2.2.2.2.2.2.1 hne).2.2⟩,
      fun h0 => ⟨(hInf.2.2.2.2.2.2.2.1 h0).1, (hInf.2.2.2.2.2.2.2.1 h0).2.2.1⟩,
      fun M => ⟨(hJet M Λ).1, (hJet M Λ).2.1, (hJet M Λ).2.2.1⟩⟩
  · exact hJ4Cal.1
  · rcases hJ4Cal.2.1 with ⟨W, hW_nhds, hW_prop⟩
    refine ⟨W, hW_nhds, ?_⟩
    intro i zc ab1 ab2 gamma z e f Dom Sgr hTSG tauRay kappa u0 hu0 hgu0 sigma0 hsig0 hsq0
    rcases hW_prop i zc ab1 ab2 gamma z e f Dom Sgr hTSG u0 hu0 hgu0 sigma0 hsig0 hsq0 with ⟨δ, sigma, hδp⟩
    refine ⟨δ, sigma, hδp.1, hδp.2.1, hδp.2.2.1, hδp.2.2.2.1, ?_⟩
    intro u hu
    have hbp := hδp.2.2.2.2.1 u hu
    have hsig_ne := hbp.1
    have htau_d := hbp.2.1
    have hsig_d := hbp.2.2.1
    have hdtau := hbp.2.2.2.1
    have hsig_ode := hbp.2.2.2.2.1
    have htc_ode := hbp.2.2.2.2.2.1
    have hWron := hbp.2.2.2.2.2.2
    have htc_d : DifferentiableAt ℂ (fun s => sigma s * tauRay s) u :=
      hsig_d.mul htau_d
    have hEv := hj4.2.2.2.2.2.2.1 sigma (fun s => sigma s * tauRay s) u
      hsig_d htc_d hsig_ne hWron
    refine ⟨hsig_ne, hdtau, hsig_ode, htc_ode, hWron, hEv.1, ?_⟩
    rw [hEv.2.1]
    exact mul_div_cancel_left₀ _ hsig_ne

private theorem j6_build_canonical_model
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h42ex : T_4_2_b_ray_object_exists)
    (h42hit : T_4_2_hit_atlas)
    (h42rep : T_4_2_flow_reparam)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57eq : T_5_7_calibrated_affine_equivalence_v1)
    (hh4dir : T_h_4_direct_fixed_rooted_counit_v1)
    {Λ : ℂ} {g : MetricField} (hg : IsMarkedEinsteinGerm Λ g) :
    ∃ (κ_can : Type) (_ : Fintype κ_can) (n_can : ℕ)
      (S_can : RayTuple κ_can) (C_can : CalibratedAffineTuple κ_can)
      (Q_can : IndependentOperatorTuple (Fin n_can))
      (h_can_to : CalibratedAffineHom κ_can (Fin n_can))
      (h_can_from : CalibratedAffineHom (Fin n_can) κ_can),
      let keep_can : MPt → Fin n_can → H3ModQ → Prop :=
        fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ Q_can.modDom 0 i
      J6CanonicalModel Λ g S_can C_can Q_can h_can_to h_can_from ∧
      ∃ A_can : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n_can)
          (fun _ : MPt => Q_can) (fun _ => (0 : MPt)) keep_can,
        J6SkyCoveringRootAtlas Q_can (fun _ => (0 : MPt)) A_can := by
  rcases h42ex Λ g hg with ⟨κ_can, hfin, S_can, h42p⟩
  have hRayObj := h42p.1
  have hRayRec := h42p.2.1
  have hCanRay := h42p.2.2
  rcases h57eq.1.1 Λ κ_can hfin S_can hRayObj g hRayRec with ⟨_, _, C_can, h57p⟩
  have hCcan := h57p.2.1
  have hRecCan := h57p.2.2.1
  have hCompat := h57p.2.2.2.2.2
  rcases hh4dir Λ κ_can C_can hCcan with ⟨n_can, Q_can, h_can_to, h_can_from, A_can, hDir⟩
  have hQcan := hDir.1
  have hLaw := hDir.2.1
  have hDarb := hDir.2.2.1
  have he0 := hDir.2.2.2.1
  have hb0 := hDir.2.2.2.2.1
  have hidx := hDir.2.2.2.2.2.1
  have hstd := hDir.2.2.2.2.2.2.1
  have hflat := hDir.2.2.2.2.2.2.2.2.1
  have hDirT := hDir.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htoBase := hDirT.1
  have hfromBase := hDirT.2.1
  have htoCmp := hDirT.2.2.1
  have hfromCmp := hDirT.2.2.2.1
  have hrt1 := hDirT.2.2.2.2.1
  have hrt2 := hDirT.2.2.2.2.2.1
  have hCQ : IsCalibratedAffineObject Λ (opToCalibratedAffine Q_can) :=
    (hi3b.1.1 Λ (Fin n_can) Q_can hQcan).1.2
  have hRecQ : CalibratedAffineRecovers (opToCalibratedAffine Q_can) g :=
    j6_direct_quant_recovers_same hi3b h57rec hCcan hCQ hRecCan htoCmp (by rw [htoBase])
  have hOutQ : J6SimultaneousOutputDiagram Λ Q_can g :=
    j6_output_congr_metric hj2 hj4 hi3a hi3b h42hit h42rep h57d hQcan hRecQ hg
  have hSkyA : J6SkyCoveringRootAtlas Q_can (fun _ => (0 : MPt)) A_can :=
    j6_skyCovering_of_direct_quant hQcan rfl A_can hidx hstd hflat
  have hMatch : match S_can with
      | (_, O, phi, alpha, c, Q, _, _, _, _, _) =>
        C_can.phi = phi ∧ C_can.alpha = alpha ∧ C_can.c = c ∧
        (∀ ab1 ab2 z, C_can.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C_can.Q x ab1 ab2 z) (Q x ab1 ab2 z)) := by
    rcases S_can with ⟨U, O, phi, alpha, c, Q, G, H, I, Y, T⟩
    rcases hCompat with ⟨_, _, _, hphi, halpha, hc, hQ0, hQsame, _⟩
    exact ⟨hphi, halpha, hc, hQ0, hQsame⟩
  exact ⟨κ_can, hfin, n_can, S_can, C_can, Q_can, h_can_to, h_can_from,
    ⟨hRayObj, hRayRec, hCanRay, hCcan, hRecCan, hMatch, hQcan, hLaw, hDarb, he0, hb0,
     htoBase, hfromBase, htoCmp, hfromCmp, hrt1, hrt2, hOutQ, A_can, hSkyA⟩,
    A_can, hSkyA⟩

private theorem j6_part2_beta
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h42hit : T_4_2_hit_atlas)
    (h42rep : T_4_2_flow_reparam)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57eq : T_5_7_calibrated_affine_equivalence_v1)
    (hh4dir : T_h_4_direct_fixed_rooted_counit_v1)
    (hh4affcomp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hh4root : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1)
    {Λ : ℂ} {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {x_s : MPt → MPt}
    {rs : MPt → ι → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x_s rs}
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (hCs : J6SkyCoveringRootAtlas O x_s Cs) :
    ∃ gE : MetricField, J6SimultaneousBetaComparison Λ O x_s Cs gE := by
  have hC : IsCalibratedAffineObject Λ (opToCalibratedAffine O) := (hi3b.1.1 Λ ι O hO).1.2
  rcases h57eq.1.2.1 Λ ι (opToCalibratedAffine O) hC with
    ⟨gE, κ_can, hfin, S_can, _, _, C_can, h_theta, h_thetaInv, h57p⟩
  have hRec := h57p.1
  have hEin := h57p.2.2.1
  have hRayObj := h57p.2.2.2.2.1
  have hRayRec := h57p.2.2.2.2.2.1
  have hCanRay := h57p.2.2.2.2.2.2.1
  have h57t := h57p.2.2.2.2.2.2.2.2
  have hCcan := h57t.1
  have hRecCan := h57t.2.1
  have hCompatCan := h57t.2.2.1
  have hThCmp := h57t.2.2.2.1
  have hThBase := h57t.2.2.2.2.1
  have hThInvCmp := h57t.2.2.2.2.2.1
  have hThInvBase := h57t.2.2.2.2.2.2.1
  have hOutO : J6SimultaneousOutputDiagram Λ O gE :=
    j6_output_congr_metric hj2 hj4 hi3a hi3b h42hit h42rep h57d hO hRec hEin
  -- Direct quantization Q(F(O))
  rcases hh4dir Λ ι (opToCalibratedAffine O) hC with
    ⟨n_FO, Q_FO, h_FO_to, h_FO_from, A_FO, hFOp⟩
  have hQFO := hFOp.1
  have hLawFO := hFOp.2.1
  have he0FO := hFOp.2.2.2.1
  have hb0FO := hFOp.2.2.2.2.1
  have hidxFO := hFOp.2.2.2.2.2.1
  have hstdFO := hFOp.2.2.2.2.2.2.1
  have hflatFO := hFOp.2.2.2.2.2.2.2.2.1
  have hFOt := hFOp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hFOtoBase := hFOt.1
  have hFOfromBase := hFOt.2.1
  have hFOtoCmp := hFOt.2.2.1
  have hFOfromCmp := hFOt.2.2.2.1
  have hrtFO1 := hFOt.2.2.2.2.1
  have hrtFO2 := hFOt.2.2.2.2.2.1
  have hCFO : IsCalibratedAffineObject Λ (opToCalibratedAffine Q_FO) :=
    (hi3b.1.1 Λ (Fin n_FO) Q_FO hQFO).1.2
  have hRecFO : CalibratedAffineRecovers (opToCalibratedAffine Q_FO) gE :=
    j6_direct_quant_recovers_same hi3b h57rec hC hCFO hRec hFOtoCmp (by rw [hFOtoBase])
  have hSkyFO : J6SkyCoveringRootAtlas Q_FO (fun _ => (0 : MPt)) A_FO :=
    j6_skyCovering_of_direct_quant hQFO rfl A_FO hidxFO hstdFO hflatFO
  -- Direct quantization Q(C_can) = Can_op(ℛ(O))
  rcases hh4dir Λ κ_can C_can hCcan with
    ⟨n_can, Q_can, h_can_to, h_can_from, A_can, hCanp⟩
  have hQcan := hCanp.1
  have hLawCan := hCanp.2.1
  have hDarbCan := hCanp.2.2.1
  have he0Can := hCanp.2.2.2.1
  have hb0Can := hCanp.2.2.2.2.1
  have hidxCan := hCanp.2.2.2.2.2.1
  have hstdCan := hCanp.2.2.2.2.2.2.1
  have hflatCan := hCanp.2.2.2.2.2.2.2.2.1
  have hCant := hCanp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCanToBase := hCant.1
  have hCanFromBase := hCant.2.1
  have hCanToCmp := hCant.2.2.1
  have hCanFromCmp := hCant.2.2.2.1
  have hrt1Can := hCant.2.2.2.2.1
  have hrt2Can := hCant.2.2.2.2.2.1
  have hCQcan : IsCalibratedAffineObject Λ (opToCalibratedAffine Q_can) :=
    (hi3b.1.1 Λ (Fin n_can) Q_can hQcan).1.2
  have hRecQcan : CalibratedAffineRecovers (opToCalibratedAffine Q_can) gE :=
    j6_direct_quant_recovers_same hi3b h57rec hCcan hCQcan hRecCan hCanToCmp (by rw [hCanToBase])
  have hOutQcan : J6SimultaneousOutputDiagram Λ Q_can gE :=
    j6_output_congr_metric hj2 hj4 hi3a hi3b h42hit h42rep h57d hQcan hRecQcan hEin
  have hSkyCan : J6SkyCoveringRootAtlas Q_can (fun _ => (0 : MPt)) A_can :=
    j6_skyCovering_of_direct_quant hQcan rfl A_can hidxCan hstdCan hflatCan
  have hMatchCan : match S_can with
      | (_, O', phi, alpha, c, Q, _, _, _, _, _) =>
        C_can.phi = phi ∧ C_can.alpha = alpha ∧ C_can.c = c ∧
        (∀ ab1 ab2 z, C_can.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O' phi (C_can.Q x ab1 ab2 z) (Q x ab1 ab2 z)) := by
    rcases S_can with ⟨U', O', phi, alpha, c, Q, G, H, I, Y, T⟩
    rcases hCompatCan with ⟨_, _, _, hphi, halpha, hc, hQ0, hQsame, _⟩
    exact ⟨hphi, halpha, hc, hQ0, hQsame⟩
  have hCanModel : J6CanonicalModel Λ gE S_can C_can Q_can h_can_to h_can_from :=
    ⟨hRayObj, hRayRec, hCanRay, hCcan, hRecCan, hMatchCan, hQcan, hLawCan, hDarbCan, he0Can, hb0Can,
     hCanToBase, hCanFromBase, hCanToCmp, hCanFromCmp, hrt1Can, hrt2Can, hOutQcan, A_can, hSkyCan⟩
  -- Construct exact canonical composites h_Qtheta = h_can_to ∘ h_theta ∘ h_FO_from and h_beta = h_Qtheta ∘ h_FO_to
  let h_Qtheta := h4CompAffHom C_can (h4CompAffHom (opToCalibratedAffine O) h_FO_from h_theta) h_can_to
  let h_QthetaInv' := h4CompAffHom (opToCalibratedAffine O) (h4CompAffHom C_can h_can_from h_thetaInv) h_FO_to
  let h_beta := h4CompAffHom (opToCalibratedAffine Q_FO) h_FO_to h_Qtheta
  let h_betaInv := h4CompAffHom (opToCalibratedAffine Q_FO) h_QthetaInv' h_FO_from
  have hFO_th : IsCalibratedAffineComparison (opToCalibratedAffine Q_FO) C_can
      (h4CompAffHom (opToCalibratedAffine O) h_FO_from h_theta) :=
    hh4affcomp Λ (Fin n_FO) ι κ_can (opToCalibratedAffine Q_FO) (opToCalibratedAffine O) C_can
      h_FO_from h_theta hCFO hC hCcan hFOfromCmp hThCmp
  have hQthCmp : IsCalibratedAffineComparison (opToCalibratedAffine Q_FO) (opToCalibratedAffine Q_can) h_Qtheta :=
    hh4affcomp Λ (Fin n_FO) κ_can (Fin n_can) (opToCalibratedAffine Q_FO) C_can (opToCalibratedAffine Q_can)
      _ h_can_to hCFO hCcan hCQcan hFO_th hCanToCmp
  have hCan_thInv : IsCalibratedAffineComparison (opToCalibratedAffine Q_can) (opToCalibratedAffine O)
      (h4CompAffHom C_can h_can_from h_thetaInv) :=
    hh4affcomp Λ (Fin n_can) κ_can ι (opToCalibratedAffine Q_can) C_can (opToCalibratedAffine O)
      h_can_from h_thetaInv hCQcan hCcan hC hCanFromCmp hThInvCmp
  have hQthInvCmp : IsCalibratedAffineComparison (opToCalibratedAffine Q_can) (opToCalibratedAffine Q_FO) h_QthetaInv' :=
    hh4affcomp Λ (Fin n_can) ι (Fin n_FO) (opToCalibratedAffine Q_can) (opToCalibratedAffine O) (opToCalibratedAffine Q_FO)
      _ h_FO_to hCQcan hC hCFO hCan_thInv hFOtoCmp
  have hBetaCmp : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q_can) h_beta :=
    hh4affcomp Λ ι (Fin n_FO) (Fin n_can) (opToCalibratedAffine O) (opToCalibratedAffine Q_FO) (opToCalibratedAffine Q_can)
      h_FO_to h_Qtheta hC hCFO hCQcan hFOtoCmp hQthCmp
  have hBetaInvCmp : IsCalibratedAffineComparison (opToCalibratedAffine Q_can) (opToCalibratedAffine O) h_betaInv :=
    hh4affcomp Λ (Fin n_can) (Fin n_FO) ι (opToCalibratedAffine Q_can) (opToCalibratedAffine Q_FO) (opToCalibratedAffine O)
      h_QthetaInv' h_FO_from hCQcan hCFO hC hQthInvCmp hFOfromCmp
  have hQthBase : h_Qtheta.base =ᶠ[𝓝 (0 : MPt)] id := by
    change (fun x => h_can_to.base (h_theta.base (h_FO_from.base x))) =ᶠ[𝓝 (0 : MPt)] id
    simp [hCanToBase, hThBase, hFOfromBase]; rfl
  have hQthInvBase : h_QthetaInv'.base =ᶠ[𝓝 (0 : MPt)] id := by
    change (fun x => h_FO_to.base (h_thetaInv.base (h_can_from.base x))) =ᶠ[𝓝 (0 : MPt)] id
    simp [hFOtoBase, hThInvBase, hCanFromBase]; rfl
  have hBetaBase : h_beta.base =ᶠ[𝓝 (0 : MPt)] id := by
    change (fun x => h_Qtheta.base (h_FO_to.base x)) =ᶠ[𝓝 (0 : MPt)] id
    simpa [hFOtoBase] using hQthBase
  have hBetaInvBase : h_betaInv.base =ᶠ[𝓝 (0 : MPt)] id := by
    change (fun x => h_FO_from.base (h_QthetaInv'.base x)) =ᶠ[𝓝 (0 : MPt)] id
    simpa [hFOfromBase] using hQthInvBase
  -- Exact h4CompAffHom germ equalities via T_5_7_affine_recognition_v1 Clause 3 + T_h_4c2c_fixed_mark_canonical_affine_composition_v1
  have hIdC := h57rec.2.1.1 Λ ι (opToCalibratedAffine O) hC
  have hIdCan := h57rec.2.1.1 Λ κ_can C_can hCcan
  have hIdFO := h57rec.2.1.1 Λ (Fin n_FO) (opToCalibratedAffine Q_FO) hCFO
  have hIdQcan := h57rec.2.1.1 Λ (Fin n_can) (opToCalibratedAffine Q_can) hCQcan
  have hThRt1 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
      (h4CompAffHom C_can h_theta h_thetaInv) (idCalibratedAffineHom (opToCalibratedAffine O)) :=
    (h57rec.2.2.1 Λ ι ι (opToCalibratedAffine O) (opToCalibratedAffine O) hC hC gE gE hRec hRec).2.2 _ _
      (hh4affcomp Λ ι κ_can ι _ C_can _ h_theta h_thetaInv hC hCcan hC hThCmp hThInvCmp) hIdC
      (by change (fun x => h_thetaInv.base (h_theta.base x)) =ᶠ[𝓝 (0 : MPt)] id; simp [hThInvBase, hThBase]; rfl)
  have hThRt2 : CalibratedAffineComparisonGermEq C_can C_can
      (h4CompAffHom (opToCalibratedAffine O) h_thetaInv h_theta) (idCalibratedAffineHom C_can) :=
    (h57rec.2.2.1 Λ κ_can κ_can C_can C_can hCcan hCcan gE gE hRecCan hRecCan).2.2 _ _
      (hh4affcomp Λ κ_can ι κ_can C_can _ C_can h_thetaInv h_theta hCcan hC hCcan hThInvCmp hThCmp) hIdCan
      (by change (fun x => h_theta.base (h_thetaInv.base x)) =ᶠ[𝓝 (0 : MPt)] id; simp [hThBase, hThInvBase]; rfl)
  have hQthRefl : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_FO) (opToCalibratedAffine Q_can)
      h_Qtheta h_Qtheta :=
    (h57rec.2.2.2 Λ (Fin n_FO) (Fin n_can) _ _ hCFO hCQcan).1 h_Qtheta hQthCmp
  have hQthRt1 : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_FO) (opToCalibratedAffine Q_FO)
      (h4CompAffHom (opToCalibratedAffine Q_can) h_Qtheta h_QthetaInv')
      (idCalibratedAffineHom (opToCalibratedAffine Q_FO)) :=
    (h57rec.2.2.1 Λ (Fin n_FO) (Fin n_FO) _ _ hCFO hCFO gE gE hRecFO hRecFO).2.2 _ _
      (hh4affcomp Λ (Fin n_FO) (Fin n_can) (Fin n_FO) _ _ _ h_Qtheta h_QthetaInv' hCFO hCQcan hCFO hQthCmp hQthInvCmp) hIdFO
      (by change (fun x => h_QthetaInv'.base (h_Qtheta.base x)) =ᶠ[𝓝 (0 : MPt)] id
          exact j6_comp_id_germ_fun hQthBase hQthInvBase)
  have hQthRt2 : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_can) (opToCalibratedAffine Q_can)
      (h4CompAffHom (opToCalibratedAffine Q_FO) h_QthetaInv' h_Qtheta)
      (idCalibratedAffineHom (opToCalibratedAffine Q_can)) :=
    (h57rec.2.2.1 Λ (Fin n_can) (Fin n_can) _ _ hCQcan hCQcan gE gE hRecQcan hRecQcan).2.2 _ _
      (hh4affcomp Λ (Fin n_can) (Fin n_FO) (Fin n_can) _ _ _ h_QthetaInv' h_Qtheta hCQcan hCFO hCQcan hQthInvCmp hQthCmp) hIdQcan
      (by change (fun x => h_Qtheta.base (h_QthetaInv'.base x)) =ᶠ[𝓝 (0 : MPt)] id
          exact j6_comp_id_germ_fun hQthInvBase hQthBase)
  have hBetaRefl : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine Q_can)
      h_beta h_beta :=
    (h57rec.2.2.2 Λ ι (Fin n_can) _ _ hC hCQcan).1 h_beta hBetaCmp
  have hBetaRt1 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
      (h4CompAffHom (opToCalibratedAffine Q_can) h_beta h_betaInv)
      (idCalibratedAffineHom (opToCalibratedAffine O)) :=
    (h57rec.2.2.1 Λ ι ι _ _ hC hC gE gE hRec hRec).2.2 _ _
      (hh4affcomp Λ ι (Fin n_can) ι _ _ _ h_beta h_betaInv hC hCQcan hC hBetaCmp hBetaInvCmp) hIdC
      (by change (fun x => h_betaInv.base (h_beta.base x)) =ᶠ[𝓝 (0 : MPt)] id
          exact j6_comp_id_germ_fun hBetaBase hBetaInvBase)
  have hBetaRt2 : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_can) (opToCalibratedAffine Q_can)
      (h4CompAffHom (opToCalibratedAffine O) h_betaInv h_beta)
      (idCalibratedAffineHom (opToCalibratedAffine Q_can)) :=
    (h57rec.2.2.1 Λ (Fin n_can) (Fin n_can) _ _ hCQcan hCQcan gE gE hRecQcan hRecQcan).2.2 _ _
      (hh4affcomp Λ (Fin n_can) ι (Fin n_can) _ _ _ h_betaInv h_beta hCQcan hC hCQcan hBetaInvCmp hBetaCmp) hIdQcan
      (by change (fun x => h_beta.base (h_betaInv.base x)) =ᶠ[𝓝 (0 : MPt)] id
          exact j6_comp_id_germ_fun hBetaInvBase hBetaBase)
  -- Lift ρ_O, Q(θ_O), and β_O = Q(θ_O) ∘ ρ_O via T_h_4c2c_fixed_mark_root_chart_selected_counit_v1
  have hRho := hh4root Λ ι (Fin n_FO) α (Fin n_FO) O Q_FO 1 (fun _ => 1) id id h_FO_to h_FO_from
    hO hQFO zero_lt_one rfl rfl rfl (hasFDerivAt_id (0 : Point))
    hFOtoCmp hFOfromCmp (by rw [hFOtoBase, hFOfromBase]; rfl) (by rw [hFOtoBase, hFOfromBase]; rfl)
    x_s (fun _ => (0 : MPt)) Cs A_FO hCs.1 hSkyFO.1 hCs.2.1 hSkyFO.2.1
    hCs.2.2.1 hSkyFO.2.2.1 hCs.2.2.2 hSkyFO.2.2.2
  have hQTh := hh4root Λ (Fin n_FO) (Fin n_can) (Fin n_FO) (Fin n_can) Q_FO Q_can
    1 (fun _ => 1) id id h_Qtheta h_QthetaInv'
    hQFO hQcan zero_lt_one rfl rfl rfl (hasFDerivAt_id (0 : Point))
    hQthCmp hQthInvCmp
    (j6_comp_id_germ hQthBase hQthInvBase) (j6_comp_id_germ hQthInvBase hQthBase)
    (fun _ => (0 : MPt)) (fun _ => (0 : MPt)) A_FO A_can
    hSkyFO.1 hSkyCan.1 hSkyFO.2.1 hSkyCan.2.1
    hSkyFO.2.2.1 hSkyCan.2.2.1 hSkyFO.2.2.2 hSkyCan.2.2.2
  have hBeta := hh4root Λ ι (Fin n_can) α (Fin n_can) O Q_can
    1 (fun _ => 1) id id h_beta h_betaInv
    hO hQcan zero_lt_one rfl rfl rfl (hasFDerivAt_id (0 : Point))
    hBetaCmp hBetaInvCmp
    (j6_comp_id_germ hBetaBase hBetaInvBase) (j6_comp_id_germ hBetaInvBase hBetaBase)
    x_s (fun _ => (0 : MPt)) Cs A_can hCs.1 hSkyCan.1 hCs.2.1 hSkyCan.2.1
    hCs.2.2.1 hSkyCan.2.2.1 hCs.2.2.2 hSkyCan.2.2.2
  exact ⟨gE, hOutO, κ_can, hfin, n_FO, n_can, S_can, C_can, Q_FO, Q_can,
    h_FO_to, h_FO_from, h_theta, h_thetaInv, h_can_to, h_can_from,
    h_Qtheta, h_QthetaInv', h_beta, h_betaInv,
    hCanModel, hQFO, hLawFO, he0FO, hb0FO, hRecFO,
    hFOtoCmp, hFOtoBase, hFOfromCmp, hFOfromBase, hrtFO1, hrtFO2,
    hThCmp, hThBase, hThInvCmp, hThInvBase, hThRt1, hThRt2,
    hQthCmp, hQthBase, hQthInvCmp, hQthInvBase, hQthRefl, hQthRt1, hQthRt2,
    hBetaCmp, hBetaBase, hBetaInvCmp, hBetaInvBase, hBetaRefl, hBetaRt1, hBetaRt2,
    A_FO, A_can, hSkyFO, hSkyCan, hRho, hQTh, hBeta⟩

private theorem j6_part2_bridge
    (hj1 : T_j_1_normal_spin_transport_and_defect_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1) :
    (∀ (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ),
      j1FullSpinConn U V (c • θ) θ = i3FullLTConn c U V θ) ∧
    (∀ (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ),
      j1ExteriorSquareMap σ μ ρ = i3ExteriorSquareMap σ μ ρ) ∧
    (∀ (g inverse : MetricField) (x : Point),
      x ∈ AnalyticMetricFrame.domain g → (∀ y b d, g y b d = g y d b) →
      (∀ b d, AnalyticAt ℂ (fun y => g y b d) x) → g x * inverse x = 1 →
      ∀ (a : Index) (Λ : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ),
        let U := ActualSpinConnection.unprimed g inverse x a
        let V := ActualSpinConnection.primed g inverse x a
        SpinConnectionAlgebra.TraceFree U ∧ SpinConnectionAlgebra.TraceFree V ∧
        (j1FullSpinConn U V ((Λ / 6) • θ) θ).trace = 0 ∧
        i3CovExtDeriv (i3FullLTConn (Λ / 6) U V θ) 0 (i3InfinityCov (Λ / 6)) = 0) ∧
    (∀ (T_LT Ex Ex' : Matrix (Fin 4) (Fin 4) ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
      T_LT * Ex = Ex' →
      Submodule.map (Matrix.toLin' T_LT) (j6TransportedPencilPlane Ex μ a b) =
        j6TransportedPencilPlane Ex' μ a b) ∧
    (∀ (Ex : Matrix (Fin 4) (Fin 4) ℂ) (k : Point) (a b : ℂ),
      Ex.det = 1 → k ≠ 0 → metricPair FixedTangent.metric k k = 0 →
      (a ≠ 0 ∨ b ≠ 0) →
      Module.finrank ℂ (j6TransportedPencilPlane Ex (i3SolderMat k) a b) = 2 ∧
      (j6TransportedPencilPlane Ex (i3SolderMat k) a b : Set (Fin 4 → ℂ)) =
        (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex
          (j4PencilMat (i3SolderMat k) a b))) : Set (Fin 4 → ℂ)) ∧
      (j6TransportedPencilPlane Ex (i3SolderMat k) 1 0 : Set (Fin 4 → ℂ)) =
        (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm Ex (i3ExteriorSquareOfTractor trX))) :
          Set (Fin 4 → ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, fun Ex k a b hdet hk hn hab => j6_part2_pencil_basic hj4 Ex k a b hdet hk hn hab⟩
  · intro c U V θ
    unfold j1FullSpinConn i3FullLTConn i3DiagSpinConn i3SpinConnBlock i3SpinConnBlockOver
    rw [hj1.2.1.1 c θ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [j1Block4, i3Block4, j1Adj2, i3Adjugate2, mul_comm]
  · intro σ ρ μ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j1ExteriorSquareMap, i3ExteriorSquareMap, i3ExteriorSquareMapOver,
        j1Block4, i3Block4, j1SymplecticJ, i3SympJOver]
  · intro g inverse x hx hsym hanal hinv a Λ θ
    have hAct := hi3a.1.2.2.2.2.2.2 g inverse x hx hsym hanal hinv a
    have hU : (ActualSpinConnection.unprimed g inverse x a).trace = 0 := hAct.1
    have hV : (ActualSpinConnection.primed g inverse x a).trace = 0 := hAct.2.1
    exact ⟨hAct.1, hAct.2.1,
      (hj1.2.1.2.2.2.2.2 (ActualSpinConnection.unprimed g inverse x a)
        (ActualSpinConnection.primed g inverse x a) ((Λ / 6) • θ) θ 0 0 0 0 0 0 hU hV).1,
      (hAct.2.2.2.2 Λ θ).2⟩
  · intro T_LT Ex Ex' μ a b hmul
    unfold j6TransportedPencilPlane
    rw [← Submodule.map_comp, ← Matrix.toLin'_mul, hmul]

private theorem j6_build_canonical_and_beta
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h42ex : T_4_2_b_ray_object_exists)
    (h42hit : T_4_2_hit_atlas)
    (h42rep : T_4_2_flow_reparam)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57eq : T_5_7_calibrated_affine_equivalence_v1)
    (hh4dir : T_h_4_direct_fixed_rooted_counit_v1)
    (hh4affcomp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {g : MetricField}
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (hRec : CalibratedAffineRecovers (opToCalibratedAffine O) g)
    (hEin : IsMarkedEinsteinGerm Λ g) :
    ∃ (κ_can : Type) (_ : Fintype κ_can) (n_can : ℕ)
      (S_can : RayTuple κ_can) (C_can : CalibratedAffineTuple κ_can)
      (Q_can : IndependentOperatorTuple (Fin n_can))
      (h_can_to : CalibratedAffineHom κ_can (Fin n_can))
      (h_can_from : CalibratedAffineHom (Fin n_can) κ_can)
      (h_beta : CalibratedAffineHom ι (Fin n_can))
      (h_betaInv : CalibratedAffineHom (Fin n_can) ι),
      let C_O := opToCalibratedAffine O
      let C_Qcan := opToCalibratedAffine Q_can
      J6CanonicalModel Λ g S_can C_can Q_can h_can_to h_can_from ∧
      IsCalibratedAffineComparison C_O C_Qcan h_beta ∧ h_beta.base = id ∧
      IsCalibratedAffineComparison C_Qcan C_O h_betaInv ∧ h_betaInv.base = id ∧
      h_betaInv.Vsrc = h_beta.Vtgt ∧
      CalibratedAffineComparisonGermEq C_O C_O
        (h4CompAffHom C_Qcan h_beta h_betaInv) (idCalibratedAffineHom C_O) ∧
      CalibratedAffineComparisonGermEq C_Qcan C_Qcan
        (h4CompAffHom C_O h_betaInv h_beta) (idCalibratedAffineHom C_Qcan) := by
  have hC : IsCalibratedAffineObject Λ (opToCalibratedAffine O) := (hi3b.1.1 Λ ι O hO).1.2
  rcases h42ex Λ g hEin with ⟨κ_can, hfin, S_can, h42p⟩
  have hRayObj := h42p.1
  have hRayRec := h42p.2.1
  have hCanRay := h42p.2.2
  rcases h57eq.1.1 Λ κ_can hfin S_can hRayObj g hRayRec with ⟨V_can, _, C_can, h57p⟩
  have hCDT := h57p.1
  have hCcan := h57p.2.1
  have hRecCan := h57p.2.2.1
  have hCompat := h57p.2.2.2.2.2
  rcases hh4dir Λ κ_can C_can hCcan with ⟨n_can, Q_can, h_can_to, h_can_from, A_can, hDir⟩
  have hQcan := hDir.1
  have hLaw := hDir.2.1
  have hDarb := hDir.2.2.1
  have he0 := hDir.2.2.2.1
  have hb0 := hDir.2.2.2.2.1
  have hidx := hDir.2.2.2.2.2.1
  have hstd := hDir.2.2.2.2.2.2.1
  have hflat := hDir.2.2.2.2.2.2.2.2.1
  have hDirT := hDir.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htoBase := hDirT.1
  have hfromBase := hDirT.2.1
  have htoCmp := hDirT.2.2.1
  have hfromCmp := hDirT.2.2.2.1
  have hrt1 := hDirT.2.2.2.2.1
  have hrt2 := hDirT.2.2.2.2.2.1
  have hCQ : IsCalibratedAffineObject Λ (opToCalibratedAffine Q_can) :=
    (hi3b.1.1 Λ (Fin n_can) Q_can hQcan).1.2
  have hRecQ : CalibratedAffineRecovers (opToCalibratedAffine Q_can) g :=
    j6_direct_quant_recovers_same hi3b h57rec hCcan hCQ hRecCan htoCmp (by rw [htoBase])
  have hOutQ : J6SimultaneousOutputDiagram Λ Q_can g :=
    j6_output_congr_metric hj2 hj4 hi3a hi3b h42hit h42rep h57d hQcan hRecQ hEin
  have hSkyA : J6SkyCoveringRootAtlas Q_can (fun _ => (0 : MPt)) A_can :=
    j6_skyCovering_of_direct_quant hQcan rfl A_can hidx hstd hflat
  have hTh_and_Match :
      (match S_can with
       | (_, O', phi, alpha, c, Q, _, _, _, _, _) =>
         C_can.phi = phi ∧ C_can.alpha = alpha ∧ C_can.c = c ∧
         (∀ ab1 ab2 z, C_can.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
         (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O' phi (C_can.Q x ab1 ab2 z) (Q x ab1 ab2 z))) ∧
      ∃ h_th : CalibratedAffineHom ι κ_can,
        IsCalibratedAffineComparison (opToCalibratedAffine O) C_can h_th ∧ h_th.base = id := by
    rcases S_can with ⟨U_S, O_S, phi_S, alpha_S, c_S, Q_S, G_S, H_S, I_S, Y_S, T_S⟩
    rcases hCompat with ⟨hUsubV, hQ0inU, hOeq, hphi, halpha, hc, hQ0, hQsame, _⟩
    have hUsubU : ∀ j, C_can.U j ⊆ U_S j := fun j => (hUsubV j).trans (hCDT.1.1 j).2
    have hTh := h57rec.1 Λ ι (opToCalibratedAffine O) hC g hRec κ_can hfin
      (U_S, O_S, phi_S, alpha_S, c_S, Q_S, G_S, H_S, I_S, Y_S, T_S)
      hRayObj hCanRay C_can hCcan hRecCan hUsubU hQ0inU hOeq hphi halpha hc hQ0 hQsame
    exact ⟨⟨hphi, halpha, hc, hQ0, hQsame⟩, hTh⟩
  have hMatch := hTh_and_Match.1
  rcases hTh_and_Match.2 with ⟨h_th, hThp⟩
  have hThCmp := hThp.1
  have hThBase := hThp.2
  have hCanModel : J6CanonicalModel Λ g S_can C_can Q_can h_can_to h_can_from :=
    ⟨hRayObj, hRayRec, hCanRay, hCcan, hRecCan, hMatch, hQcan, hLaw, hDarb, he0, hb0,
     htoBase, hfromBase, htoCmp, hfromCmp, hrt1, hrt2, hOutQ, A_can, hSkyA⟩
  let h_beta := h4CompAffHom C_can h_th h_can_to
  have hBetaCmp : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine Q_can) h_beta :=
    hh4affcomp Λ ι κ_can (Fin n_can) (opToCalibratedAffine O) C_can (opToCalibratedAffine Q_can)
      h_th h_can_to hC hCcan hCQ hThCmp htoCmp
  have hBetaBase : h_beta.base = id := by
    funext x
    change h_can_to.base (h_th.base x) = x
    simp [htoBase, hThBase]
  rcases h57rec.2.1.2.2 Λ ι (Fin n_can) (opToCalibratedAffine O) (opToCalibratedAffine Q_can)
      hC hCQ h_beta hBetaCmp with ⟨h_betaInv, hInvp⟩
  have hBetaInvCmp := hInvp.1
  have hBetaInvBase : h_betaInv.base = id := hInvp.2.2.2.1 hBetaBase
  have hVeq := hInvp.2.2.2.2.1
  have hIdO := h57rec.2.1.1 Λ ι (opToCalibratedAffine O) hC
  have hIdQ := h57rec.2.1.1 Λ (Fin n_can) (opToCalibratedAffine Q_can) hCQ
  have hRt1 : CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
      (h4CompAffHom (opToCalibratedAffine Q_can) h_beta h_betaInv)
      (idCalibratedAffineHom (opToCalibratedAffine O)) :=
    (h57rec.2.2.1 Λ ι ι _ _ hC hC g g hRec hRec).2.2 _ _
      (hh4affcomp Λ ι (Fin n_can) ι _ _ _ h_beta h_betaInv hC hCQ hC hBetaCmp hBetaInvCmp) hIdO
      (by change (fun x => h_betaInv.base (h_beta.base x)) =ᶠ[𝓝 (0 : MPt)] id; simp [hBetaInvBase, hBetaBase]; rfl)
  have hRt2 : CalibratedAffineComparisonGermEq (opToCalibratedAffine Q_can) (opToCalibratedAffine Q_can)
      (h4CompAffHom (opToCalibratedAffine O) h_betaInv h_beta)
      (idCalibratedAffineHom (opToCalibratedAffine Q_can)) :=
    (h57rec.2.2.1 Λ (Fin n_can) (Fin n_can) _ _ hCQ hCQ g g hRecQ hRecQ).2.2 _ _
      (hh4affcomp Λ (Fin n_can) ι (Fin n_can) _ _ _ h_betaInv h_beta hCQ hC hCQ hBetaInvCmp hBetaCmp) hIdQ
      (by change (fun x => h_beta.base (h_betaInv.base x)) =ᶠ[𝓝 (0 : MPt)] id; simp [hBetaBase, hBetaInvBase]; rfl)
  exact ⟨κ_can, hfin, n_can, S_can, C_can, Q_can, h_can_to, h_can_from, h_beta, h_betaInv,
    hCanModel, hBetaCmp, hBetaBase, hBetaInvCmp, hBetaInvBase, hVeq, hRt1, hRt2⟩

/-! ### Main Theorem Assembly: Strictly 1 Public Declaration Matching Exact `--uses` Binder Order -/

/-- Solution proof of **Helper Theorem J.6a** (`T_j_6a_curved_lt_bundle_and_beta_v1`). -/
theorem S_j_6a_curved_lt_bundle_and_beta_v1_v1
    (hj1 : T_j_1_normal_spin_transport_and_defect_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h42ex : T_4_2_b_ray_object_exists)
    (h42hit : T_4_2_hit_atlas)
    (h42rep : T_4_2_flow_reparam)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57eq : T_5_7_calibrated_affine_equivalence_v1)
    (hh4dir : T_h_4_direct_fixed_rooted_counit_v1)
    (hh4affcomp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hh4root : T_h_4c2c_fixed_mark_root_chart_selected_counit_v1) :
    T_j_6a_curved_lt_bundle_and_beta_v1 := by
  refine ⟨?_, ?_⟩
  -- Part 1: Exact Part II of Theorem J.6
  · refine ⟨?_, ?_, ?_, ?_, ?_, j6_part2_bridge hj1 hj4 hi3a⟩
    · intro Λ₁ Λ₂ ι O hO₁ hO₂
      exact hi3b.1.2.1 Λ₁ Λ₂ ι (opToCalibratedAffine O)
        (hi3b.1.1 Λ₁ ι O hO₁).1.2 (hi3b.1.1 Λ₂ ι O hO₂).1.2
    · intro Λ ι O hO
      have hC := (hi3b.1.1 Λ ι O hO).1.2
      rcases hi3b.1.2.2.1 Λ ι (opToCalibratedAffine O) hC with ⟨gE, hgE⟩
      exact ⟨gE, j6_output_congr_metric hj2 hj4 hi3a hi3b h42hit h42rep h57d hO hgE.1 hgE.2.2.1⟩
    · intro ι D hReg
      rcases hj2.2.2.1.2.2.1 ι D hReg with ⟨g, hg⟩
      refine ⟨g, hg.1, hg.2.1, hg.2.2.1, fun ω hω hω0 => ?_⟩
      have h3c := hg.2.2.2 ω hω hω0
      have hω0_ne : ω 0 ≠ 0 := by rw [hω0]; exact hReg.2.2.2.2.2.2.1
      have hAll := j6_sky_null_parallel_all hi3b h57d (i2ToCalibratedAffine D)
        hReg.2.1 hReg.2.2.2.2.1 hReg.2.2.2.2.2.1 hReg.2.2.2.2.2.2.2.2.2 hg.1 hω hω0_ne
      exact ⟨hAll, h3c.2.1, h3c.2.2.1, h3c.2.2.2⟩
    · intro Λ ι α _ O x_s rs Cs hO hCs
      exact j6_part2_beta hj2 hj4 hi3a hi3b h42hit h42rep h57d h57rec h57eq hh4dir hh4affcomp hh4root hO hCs
    · intro Λ ι α O x R_old hO hR
      have hC := (hi3b.1.1 Λ ι O hO).1.2
      rcases hh4dir Λ ι (opToCalibratedAffine O) hC with ⟨n, Q_FO, h_to, h_from, A_Q, hDir⟩
      have hDirT := hDir.2.2.2.2.2.2.2.2.2.2.2.2.2
      rcases hDirT.2.2.2.2.2.2 O α x R_old rfl hO hR.1 hR.2.1 hR.2.2.1 hR.2.2.2 with ⟨Froot, hFix⟩
      exact ⟨n, Q_FO, h_to, h_from, Froot, hDir.1, hDir.2.1, hDir.2.2.2.1, hDir.2.2.2.2.1,
        hDirT.2.2.1, hDirT.2.2.2.1, hDirT.1, hDirT.2.1, A_Q, hFix⟩
  -- Part 2: Reusable curved local-twistor cocycle & canonical model builders
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro Λ g F ρ y hy hgReg hRad v
      exact j6_frameConn_eta_skew (Λ := Λ) hj2 hy hgReg hRad v
    · intro Λ gE hEin F γ ρ₀ R K T r_cap T_cap hRpos h3RT hRρ hKpos hrcap hTcap
        hgReg hFam hγAn hFClose hγVel hHitData hTrans
      exact j6_curved_lt_cocycle_on hj2 h42rep hEin hRpos h3RT hRρ hKpos hrcap hTcap
        hgReg hFam hγAn hFClose hγVel hHitData hTrans
    · intro Λ ι O gE hO hRec hEin
      exact j6_output_congr_metric hj2 hj4 hi3a hi3b h42hit h42rep h57d hO hRec hEin
    · intro Λ g hg
      exact j6_build_canonical_model hj2 hj4 hi3a hi3b h42ex h42hit h42rep h57d h57rec h57eq hh4dir hg
    · intro Λ ι O g hO hRec hEin
      exact j6_build_canonical_and_beta hj2 hj4 hi3a hi3b h42ex h42hit h42rep h57d h57rec h57eq hh4dir hh4affcomp hO hRec hEin

end ProjectiveTwistorEinsteinGerms.Cards

end
