module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6b_curved_lt_naturality_and_lorentz_ode_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_point_pencil_and_affine_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_spin_local_twistor_algebra_and_lorentz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_projective_infinity_tractor_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1

/-!
# Solution Card for Helper Theorem J.6b (`S_j_6b_curved_lt_naturality_and_lorentz_ode_v1_v1`)

Strictly 1 public declaration (`theorem S_j_6b_curved_lt_naturality_and_lorentz_ode_v1_v1`), zero
`S_extra_defs`, zero `C_*`/`S_*`/direct-`D_*` imports, complete proof with zero warnings, zero
division by `Λ`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Private Utility Lemmas -/

private theorem j6_hit_reg {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
      (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0 := h.2.2.2.2.1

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

private theorem j6_hit_an {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) :=
  h.2.2.2.2.2.2.2.2.2.1

private theorem j6_hit_fclose {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ y : Point, ‖y‖ < R → ∀ a b : Index,
      ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
      ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 :=
  h.2.2.2.2.2.2.2.2.2.2.1

private theorem j6_hit_vel {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
      metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k :=
  h.2.2.2.2.2.2.2.2.2.2.2.1


private theorem j6_i3a_one (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1) :
    i3FullSpinMatrix 1 = 1 := hi3a.2.2.2.1.1

private theorem j6_i3a_mul (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (g h : FullSpinGroup.Spin) :
    i3FullSpinMatrix (g * h) = i3FullSpinMatrix g * i3FullSpinMatrix h := hi3a.2.2.2.1.2.1 g h

private theorem j6_i3a_inv_det (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (g : FullSpinGroup.Spin) :
    i3FullSpinMatrix g * i3FullSpinMatrix g⁻¹ = 1 ∧
    i3FullSpinMatrix g⁻¹ * i3FullSpinMatrix g = 1 ∧
    (i3FullSpinMatrix g).det = 1 := hi3a.2.2.2.1.2.2.1 g

private theorem j6_i3a_solder (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (g : FullSpinGroup.Spin) (v : Point) :
    i3SolderMat (FullSpinGroup.vectorAction g v) = g.1.val * i3SolderMat v * g.2.val.transpose :=
  hi3a.2.2.2.1.2.2.2.2.1 g v

private theorem j6_i3a_conn (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (g : FullSpinGroup.Spin) (c : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ) :
    i3FullSpinMatrix g * i3SpinConnBlock c θ * i3FullSpinMatrix g⁻¹ =
      i3SpinConnBlock c (g.1.val * θ * g.2.val.transpose) :=
  hi3a.2.2.2.1.2.2.2.2.2.1 g c θ

private theorem j6_i3a_ext_equiv (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (g : FullSpinGroup.Spin) (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) :
    (i3FullSpinMatrix g⁻¹).transpose * i3ExteriorSquareMap σ μ ρ * i3FullSpinMatrix g⁻¹ =
      i3ExteriorSquareMap σ (g.1.val * μ * g.2.val.transpose) ρ :=
  hi3a.2.2.2.1.2.2.2.2.2.2.1 g σ ρ μ

private theorem j6_i3a_inf (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (g : FullSpinGroup.Spin) (c : ℂ) :
    (i3FullSpinMatrix g⁻¹).transpose * i3InfinityCov c * i3FullSpinMatrix g⁻¹ = i3InfinityCov c ∧
    i3FullSpinMatrix g * i3InfinityContra c * (i3FullSpinMatrix g).transpose = i3InfinityContra c :=
  hi3a.2.2.2.1.2.2.2.2.2.2.2.1 g c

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

private theorem j6_block4_sub (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    i3Block4 A₁ B₁ C₁ D₁ - i3Block4 A₂ B₂ C₂ D₂ =
      i3Block4 (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j6_block4_zero :
    i3Block4 (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 = 0 := by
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

private theorem j6_markedEinstein_congr {Λ : ℂ} {g₁ g₂ : MetricField}
    (hEin : IsMarkedEinsteinGerm Λ g₁) (hg : g₁ =ᶠ[𝓝 (0 : Point)] g₂) :
    IsMarkedEinsteinGerm Λ g₂ := by
  refine ⟨fun i j => (hEin.1 i j).congr (hg.mono fun y hy => congrFun (congrFun hy i) j), ?_,
    by rw [← hg.self_of_nhds]; exact hEin.2.2.1, ?_⟩
  · filter_upwards [hEin.2.1, hg] with x hs hgx i j
    rw [← hgx]; exact hs i j
  · filter_upwards [hEin.2.2.2, hg.eventually_nhds] with x hric hgx b c
    rw [← j6_ricci_congr hgx b c, ← hgx.self_of_nhds]
    exact hric b c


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

private theorem j6_sl2_val_inv (g : FullSpinGroup.Factor) :
    (g⁻¹ : FullSpinGroup.Factor).val = g.val⁻¹ :=
  (Matrix.inv_eq_right_inv (congrArg Subtype.val (mul_inv_cancel g))).symm


private theorem j6_block4_add_sub_diag (A₁ B C D₁ A₂ D₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (i3Block4 A₁ 0 0 (-D₁.transpose) + i3Block4 0 B C 0) - i3Block4 A₂ 0 0 (-D₂.transpose) =
      i3Block4 (A₁ - A₂) 0 0 (-(D₁ - D₂).transpose) + i3Block4 0 B C 0 := by
  rw [j6_block4_add, j6_block4_sub, j6_block4_add]
  simp only [add_zero, zero_add, sub_zero, Matrix.transpose_sub, neg_sub, sub_neg_eq_add]
  rw [sub_eq_neg_add D₂.transpose D₁.transpose]

private theorem j6_diffAt_fullSpinMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : E → FullSpinGroup.Spin} {w : E}
    (hA : ∀ r s : Fin 2, DifferentiableAt ℂ (fun u => (S u).1.val r s) w)
    (hB : ∀ r s : Fin 2, DifferentiableAt ℂ (fun u => (S u).2.val r s) w)
    (p q : Fin 4) : DifferentiableAt ℂ (fun u => i3FullSpinMatrix (S u) p q) w := by
  have hEq : (fun u => i3FullSpinMatrix (S u) p q) =
      fun u => i3Block4 (S u).1.val 0 0 (i3Adjugate2 (S u).2.val).transpose p q := by
    funext u
    have hBinv : ((S u).2⁻¹ : FullSpinGroup.Factor).val = i3Adjugate2 (S u).2.val :=
      (j6_sl2_val_inv (S u).2).trans (j6_sl2_inv_eq_adj (S u).2.det_coe)
    simp [i3FullSpinMatrix, hBinv]
  rw [hEq]
  fin_cases p <;> fin_cases q <;>
    simp only [i3Block4, i3Adjugate2, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] <;>
    first
      | exact hA _ _
      | exact hB _ _
      | exact (hB _ _).neg
      | exact differentiableAt_const (0 : ℂ)

private theorem j6_hasDerivAt_block4
    {A B C D : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {dA dB dC dD : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}
    (hA : ∀ a b : Fin 2, HasDerivAt (fun s => A s a b) (dA a b) t)
    (hB : ∀ a b : Fin 2, HasDerivAt (fun s => B s a b) (dB a b) t)
    (hC : ∀ a b : Fin 2, HasDerivAt (fun s => C s a b) (dC a b) t)
    (hD : ∀ a b : Fin 2, HasDerivAt (fun s => D s a b) (dD a b) t)
    (i j : Fin 4) :
    HasDerivAt (fun s => i3Block4 (A s) (B s) (C s) (D s) i j) (i3Block4 dA dB dC dD i j) t := by
  fin_cases i <;> fin_cases j <;> dsimp [i3Block4] <;>
    first | exact hA _ _ | exact hB _ _ | exact hC _ _ | exact hD _ _

private theorem j6_lt_of_lt_div_five {a r : ℝ} (hr : 0 < r) (h : a < r / 5) : a < r := by
  linarith only [hr, h]


private theorem j6_fixed_comp_pullback {ι κ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    {h : CalibratedAffineHom ι κ} {hInv : CalibratedAffineHom κ ι}
    (hh : IsCalibratedAffineComparison C₁ C₂ h) (hhBase : h.base = id)
    (hhInv : IsCalibratedAffineComparison C₂ C₁ hInv) (_hhInvBase : hInv.base = id)
    (hVeq : hInv.Vsrc = h.Vtgt) :
    ∃ W : Set MPt, IsOpen W ∧ (0 : MPt) ∈ W ∧
      ∀ F : MPt → MPt, AnalyticAt ℂ F 0 → F 0 ∈ W →
        IsCalibratedAffineComparison
          (calibratedAffineBasePullback F C₁) (calibratedAffineBasePullback F C₂) h := by
  rcases hh with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hEv1⟩
  have hEv2 := hhInv.2.2.2.2.2.2.2.2.2.2.2.2
  rcases _root_.mem_nhds_iff.mp (hEv1.and hEv2) with ⟨W, hWsub, hWopen, h0W⟩
  refine ⟨W, hWopen, h0W, ?_⟩
  intro F hF hF0
  have hF0_pair := hWsub hF0
  refine ⟨h1, h2, h3, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  · refine ⟨h4.1, ?_⟩
    rintro p ⟨ab1, ab2, z, rfl⟩
    rcases hF0_pair.1 with ⟨r1, r2, hr⟩
    rcases (hr ab1 ab2 z).1 with ⟨p₀, hp1, hp2, _⟩
    exact ⟨p₀, hp1, hp2⟩
  · refine ⟨h5.1, ?_⟩
    rintro q ⟨ab1, ab2, z, rfl⟩
    rcases hF0_pair.2 with ⟨r1, r2, hr⟩
    rcases (hr ab1 ab2 z).1 with ⟨q₀, hq1, hq2, _⟩
    rw [hVeq] at hq2
    exact ⟨q₀, hq1, hq2⟩
  · have hFW : ∀ᶠ x in 𝓝 (0 : MPt), F x ∈ W :=
      hF.continuousAt.eventually (hWopen.mem_nhds hF0)
    filter_upwards [hFW] with x hx
    simpa [calibratedAffineBasePullback, hhBase] using (hWsub hx).1

private theorem j6_part3a_pencil_equivariance
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (g : FullSpinGroup.Spin) (k : Point) (a b : ℂ) :
    let L := i3FullSpinMatrix g
    Matrix.toLin' L '' (j4PencilKer (i3SolderMat k) a b : Set (Fin 4 → ℂ)) =
      (j4PencilKer (i3SolderMat (FullSpinGroup.vectorAction g k)) a b : Set (Fin 4 → ℂ)) := by
  intro L
  have hLinvR : L * i3FullSpinMatrix g⁻¹ = 1 := (j6_i3a_inv_det hi3a g).1
  have hLinvL : i3FullSpinMatrix g⁻¹ * L = 1 := (j6_i3a_inv_det hi3a g).2.1
  have hSold : i3SolderMat (FullSpinGroup.vectorAction g k) =
      g.1.val * i3SolderMat k * g.2.val.transpose := j6_i3a_solder hi3a g k
  have hMat : (i3FullSpinMatrix g⁻¹).transpose * j4PencilMat (i3SolderMat k) a b *
      i3FullSpinMatrix g⁻¹ = j4PencilMat (i3SolderMat (FullSpinGroup.vectorAction g k)) a b := by
    rw [← hj4.2.2.1.2.2.1 a b k, ← hj4.2.2.1.2.2.1 a b (FullSpinGroup.vectorAction g k)]
    have htrMu : ∀ (σ ρ : ℂ) (μ : Point), trMu (trVec σ μ ρ) = μ := by
      intro σ ρ μ
      funext ⟨p, q⟩
      fin_cases p <;> fin_cases q <;> rfl
    have hSold0 : i3SolderMat 0 = 0 := by
      ext i j; rfl
    have hX : (i3FullSpinMatrix g⁻¹).transpose * i3ExteriorSquareOfTractor trX *
        i3FullSpinMatrix g⁻¹ = i3ExteriorSquareOfTractor trX := by
      have h := j6_i3a_ext_equiv hi3a g 0 1 0
      have hEq : i3ExteriorSquareOfTractor trX = i3ExteriorSquareMap 0 0 1 := by
        simp only [i3ExteriorSquareOfTractor, trX, htrMu, hSold0]; rfl
      rw [hEq]
      simpa only [Matrix.mul_zero, Matrix.zero_mul] using h
    have hK : (i3FullSpinMatrix g⁻¹).transpose * i3ExteriorSquareOfTractor (trTheta k) *
        i3FullSpinMatrix g⁻¹ =
        i3ExteriorSquareOfTractor (trTheta (FullSpinGroup.vectorAction g k)) := by
      have h := j6_i3a_ext_equiv hi3a g 0 0 (i3SolderMat k)
      rw [← hSold] at h
      have hEq1 : i3ExteriorSquareOfTractor (trTheta k) =
          i3ExteriorSquareMap 0 (i3SolderMat k) 0 := by
        simp only [i3ExteriorSquareOfTractor, trTheta, htrMu]; rfl
      have hEq2 : i3ExteriorSquareOfTractor (trTheta (FullSpinGroup.vectorAction g k)) =
          i3ExteriorSquareMap 0 (i3SolderMat (FullSpinGroup.vectorAction g k)) 0 := by
        simp only [i3ExteriorSquareOfTractor, trTheta, htrMu]; rfl
      rw [hEq1, hEq2]
      exact h
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hX, hK]
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, j4PencilKer, LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hMat, Matrix.mulVec_mulVec, Matrix.mul_assoc, hLinvL, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  · intro hy
    refine ⟨(i3FullSpinMatrix g⁻¹).mulVec y, ?_, ?_⟩
    · have hTr : L.transpose * (i3FullSpinMatrix g⁻¹).transpose = 1 := by
        rw [← Matrix.transpose_mul, hLinvL, Matrix.transpose_one]
      have h1 : L.transpose.mulVec
          ((j4PencilMat (i3SolderMat (FullSpinGroup.vectorAction g k)) a b).mulVec y) = 0 := by
        rw [hy, Matrix.mulVec_zero]
      rw [← hMat, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hTr, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
      exact h1
    · rw [Matrix.mulVec_mulVec, hLinvR, Matrix.one_mulVec]

private theorem j6_hitBase_differentiable (c : Bool × Bool) :
    Differentiable ℂ (hitBase c) := by
  have hne1 : p1Other c.1 ≠ p1Hat c.1 := by cases c.1 <;> decide
  have hne2 : p1Other c.2 ≠ p1Hat c.2 := by cases c.2 <;> decide
  intro w
  rw [differentiableAt_pi]
  intro p
  by_cases h1 : p = (p1Hat c.1, p1Hat c.2)
  · have hEq : (fun w' => hitBase c w' p) = fun _ => (0 : ℂ) := by
      ext w'; simp [hitBase, h1]
    rw [hEq]; exact differentiableAt_const 0
  · by_cases h2 : p = (p1Other c.1, p1Hat c.2)
    · have hEq : (fun w' => hitBase c w' p) = fun w' => w' 0 := by
        ext w'; simp [hitBase, h2, hne1]
      rw [hEq]; exact differentiableAt_pi.mp differentiableAt_id 0
    · by_cases h3 : p = (p1Hat c.1, p1Other c.2)
      · have hEq : (fun w' => hitBase c w' p) = fun w' => w' 1 := by
          ext w'; simp [hitBase, h3, hne2]
        rw [hEq]; exact differentiableAt_pi.mp differentiableAt_id 1
      · have hEq : (fun w' => hitBase c w' p) = fun w' => w' 2 := by
          ext w'; simp [hitBase, h1, h2, h3]
        rw [hEq]; exact differentiableAt_pi.mp differentiableAt_id 2


private theorem j6_part3b_moving :
    (∀ (D : Set ℂ) (L dL Γ₁ G₁ : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      J2IsRayMatrixODEOn D Γ₁ G₁ →
      (∀ t ∈ D, (L t).det = 1) →
      (∀ t ∈ D, ∀ i j : Fin 4, HasDerivAt (fun s => L s i j) (dL t i j) t) →
      let G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => L t * G₁ t * (L 0)⁻¹
      J2IsRayMatrixODEOn D (j6MovingGaugeConn L dL Γ₁) G₂ ∧
      ((∀ t ∈ D, (G₁ t).det = 1) → ∀ t ∈ D, (G₂ t).det = 1)) ∧
    (∀ {ι κ μ : Type}
      (U₁ : ι → Set (Fin 5 → ℂ)) (O₁ : ι → ι → Set (Fin 5 → ℂ))
      (φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (U₂ : κ → Set (Fin 5 → ℂ)) (O₂ : κ → κ → Set (Fin 5 → ℂ))
      (φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (T₁ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (T₂ : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (T₃ : μ → μ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (idx₁ : ι → κ) (idx₂ : κ → μ)
      (f₁ : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (f₂ : κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (B₁ : ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (B₂ : κ → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i, DifferentiableOn ℂ (f₁ i) (U₁ i) ∧ Set.MapsTo (f₁ i) (U₁ i) (U₂ (idx₁ i))) →
      (∀ i j, ∀ w ∈ O₁ i j, f₁ i w ∈ O₂ (idx₁ i) (idx₁ j) ∧
        f₁ j (φ₁ i j w) = φ₂ (idx₁ i) (idx₁ j) (f₁ i w)) →
      J6MovingBundleComparison U₁ O₁ φ₁ T₁ T₂ idx₁ f₁ B₁ →
      J6MovingBundleComparison U₂ O₂ φ₂ T₂ T₃ idx₂ f₂ B₂ →
      J6MovingBundleComparison U₁ O₁ φ₁ T₁ T₃ (idx₂ ∘ idx₁) (fun i w => f₂ (idx₁ i) (f₁ i w))
        (j6CompBundleMap idx₁ f₁ B₁ B₂)) := by
  refine ⟨?_, ?_⟩
  · intro D L dL Γ₁ G₁ hODE hLdet hLderiv
    rcases hODE with ⟨h0D, hG0, hGderiv⟩
    have hL0u : IsUnit (L 0).det := by rw [hLdet 0 h0D]; exact isUnit_one
    refine ⟨⟨h0D, ?_, ?_⟩, ?_⟩
    · simp [hG0, Matrix.mul_nonsing_inv (L 0) hL0u]
    · intro t ht i j
      have hLtu : IsUnit (L t).det := by rw [hLdet t ht]; exact isUnit_one
      have hLtInv : (L t)⁻¹ * L t = 1 := Matrix.nonsing_inv_mul (L t) hLtu
      have hEntry : (fun s => (L s * G₁ s * (L 0)⁻¹) i j) =
          fun s => ∑ k : Fin 4, (∑ m : Fin 4, L s i m * G₁ s m k) * (L 0)⁻¹ k j := by
        ext s; simp [Matrix.mul_apply]
      rw [hEntry]
      have hD : HasDerivAt
          (fun s => ∑ k : Fin 4, (∑ m : Fin 4, L s i m * G₁ s m k) * (L 0)⁻¹ k j)
          (∑ k : Fin 4,
            (∑ m : Fin 4, (dL t i m * G₁ t m k + L t i m * (-(Γ₁ t * G₁ t) m k))) *
              (L 0)⁻¹ k j) t := by
        refine HasDerivAt.fun_sum fun k _ => HasDerivAt.mul_const ?_ ((L 0)⁻¹ k j)
        refine HasDerivAt.fun_sum fun m _ => (hLderiv t ht i m).mul (hGderiv t ht m k)
      convert hD using 1
      have hMatEq : -(j6MovingGaugeConn L dL Γ₁ t * (L t * G₁ t * (L 0)⁻¹)) =
          (dL t * G₁ t - L t * (Γ₁ t * G₁ t)) * (L 0)⁻¹ := by
        unfold j6MovingGaugeConn
        calc -( (L t * Γ₁ t * (L t)⁻¹ - dL t * (L t)⁻¹) * (L t * G₁ t * (L 0)⁻¹) )
            = (dL t * (L t)⁻¹ - L t * Γ₁ t * (L t)⁻¹) * (L t * G₁ t * (L 0)⁻¹) := by
              rw [← neg_mul, neg_sub]
          _ = (dL t * ((L t)⁻¹ * L t) * G₁ t - L t * Γ₁ t * ((L t)⁻¹ * L t) * G₁ t) * (L 0)⁻¹ := by
              simp only [Matrix.sub_mul, Matrix.mul_assoc]
          _ = (dL t * G₁ t - L t * (Γ₁ t * G₁ t)) * (L 0)⁻¹ := by
              rw [hLtInv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      change -(j6MovingGaugeConn L dL Γ₁ t * (L t * G₁ t * (L 0)⁻¹)) i j = _
      rw [← Matrix.neg_apply, hMatEq]
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, sub_eq_add_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_neg]
    · intro hGdet t ht
      simp [Matrix.det_mul, Matrix.det_nonsing_inv, hLdet t ht, hGdet t ht, hLdet 0 h0D]
  · intro ι κ μ U₁ O₁ φ₁ U₂ O₂ φ₂ T₁ T₂ T₃ idx₁ idx₂ f₁ f₂ B₁ B₂ hf₁ hOv₁ hB₁ hB₂
    rcases hB₁ with ⟨hB₁diff, hB₁det, hB₁coc⟩
    rcases hB₂ with ⟨hB₂diff, hB₂det, hB₂coc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i a b
      have hEq : (fun w => j6CompBundleMap idx₁ f₁ B₁ B₂ i w a b) =
          fun w => ∑ k : Fin 4, B₂ (idx₁ i) (f₁ i w) a k * B₁ i w k b := by
        ext w; simp [j6CompBundleMap, Matrix.mul_apply]
      rw [hEq]
      refine DifferentiableOn.fun_sum fun k _ => ?_
      exact ((hB₂diff (idx₁ i) a k).comp (hf₁ i).1 (hf₁ i).2).mul (hB₁diff i k b)
    · intro i w hw
      simp [j6CompBundleMap, Matrix.det_mul, hB₁det i w hw, hB₂det (idx₁ i) (f₁ i w) ((hf₁ i).2 hw)]
    · intro i j w hw
      rcases hOv₁ i j w hw with ⟨hf1_ov, hf1_comm⟩
      simp only [j6CompBundleMap, Function.comp_apply]
      rw [hf1_comm, Matrix.mul_assoc, hB₁coc i j w hw, ← Matrix.mul_assoc,
        hB₂coc (idx₁ i) (idx₁ j) (f₁ i w) hf1_ov, Matrix.mul_assoc]

private theorem j6_block4_diag_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    i3Block4 A 0 0 B * i3Block4 C 0 0 D = i3Block4 (A * C) 0 0 (B * D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [i3Block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem j6_jacobian_mulVec (χ : Point → Point) (x v : Point) :
    (ActualNonlinearMetricPullback.jacobian χ x).mulVec v = fderiv ℂ χ x v := by
  have h1 : Matrix.toLin' (ActualNonlinearMetricPullback.jacobian χ x) = (fderiv ℂ χ x).toLinearMap := by
    simp [ActualNonlinearMetricPullback.jacobian]
  exact congrArg (fun L : Point →ₗ[ℂ] Point => L v) h1

private theorem j6_jacobian_analyticAt {χ : Point → Point} {x : Point} (hχ : AnalyticAt ℂ χ x)
    (a b : Index) : AnalyticAt ℂ (fun y => ActualNonlinearMetricPullback.jacobian χ y a b) x := by
  change AnalyticAt ℂ (fun y => fderiv ℂ χ y (Pi.single b (1 : ℂ)) a) x
  exact (((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
    (ContinuousLinearMap.apply ℂ Point (Pi.single b (1 : ℂ)))).analyticAt _).comp hχ.fderiv

private theorem j6_hasDerivAt_comp_point {f : Point → ℂ} {γ : ℂ → Point} {v : Point} {t : ℂ}
    (hf : AnalyticAt ℂ f (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => f (γ s)) (∑ a : Index, coordPartial a f (γ t) * v a) t := by
  have hcomp := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t hγ
  refine hcomp.congr_deriv ?_
  have hv : v = ∑ a : Index, v a • Pi.single a (1 : ℂ) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 1
  have hfd' : HasFDerivAt f (fderiv ℂ f (γ t)) (shift (γ t) a 0) := by
    simpa [shift_zero] using hf.differentiableAt.hasFDerivAt
  exact (hfd'.comp_hasDerivAt 0 (j6_hasDerivAt_shift (γ t) a)).deriv.symm

private theorem j6_coordPartial_analyticAt {f : Point → ℂ} {x : Point} (hf : AnalyticAt ℂ f x)
    (a : Index) : AnalyticAt ℂ (fun y => coordPartial a f y) x :=
  j6_analyticAt_coordPartial hf a

private theorem j6_spin_lift_near_one
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {ρ : ℝ} {R : Point → Matrix Index Index ℂ}
    (hρ : 0 < ρ)
    (hRan : ∀ y ∈ Metric.ball (0 : Point) ρ, ∀ a b : Index, AnalyticAt ℂ (fun x => R x a b) y)
    (hR0 : R 0 = 1)
    (hRorth : ∀ y ∈ Metric.ball (0 : Point) ρ, (R y).transpose * FixedTangent.metric * R y = FixedTangent.metric) :
    ∃ (r_lift : ℝ) (S : Point → FullSpinGroup.Spin),
      0 < r_lift ∧ r_lift ≤ ρ ∧ S 0 = 1 ∧
      (∀ y ∈ Metric.ball (0 : Point) r_lift,
        FullSpinGroup.vectorMatrix (S y) = R y ∧
        ∀ a b : Fin 2, AnalyticAt ℂ (fun x => (S x).1.val a b) y ∧
          AnalyticAt ℂ (fun x => (S x).2.val a b) y) := by
  have hRdet : ∀ y ∈ Metric.ball (0 : Point) ρ, (R y).det ≠ 0 :=
    fun y hy => j6_frame_det_ne_zero (hRorth y hy)
  let dR_rad : Point × ℂ → Matrix Index Index ℂ := fun p a b =>
    ∑ c : Index, coordPartial c (fun z => R z a b) (p.2 • p.1) * p.1 c
  let N_rad : Point × ℂ → Matrix Index Index ℂ := fun p =>
    -(dR_rad p * (R (p.2 • p.1))⁻¹)
  let Γ_rad : Point × ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun p =>
    i3Block4 (SpinConnectionAlgebra.alpha (N_rad p)) 0 0 (SpinConnectionAlgebra.beta (N_rad p))
  have hsmul_an : AnalyticAt ℂ (fun p : Point × ℂ => p.2 • p.1) ((0 : Point), (0 : ℂ)) :=
    (ContinuousLinearMap.snd ℂ Point ℂ).analyticAt _ |>.smul ((ContinuousLinearMap.fst ℂ Point ℂ).analyticAt _)
  have h0ρ : (0 : Point) ∈ Metric.ball (0 : Point) ρ := by simpa using hρ
  have hR_comp_an : ∀ a b : Index, AnalyticAt ℂ (fun p : Point × ℂ => R (p.2 • p.1) a b) (0, 0) :=
    fun a b => (hRan 0 h0ρ a b).comp_of_eq hsmul_an (by simp)
  have hRinv_comp_an : ∀ a b : Index, AnalyticAt ℂ (fun p : Point × ℂ => (R (p.2 • p.1))⁻¹ a b) (0, 0) :=
    j6_analyticAt_inv hR_comp_an (by simp [hR0])
  have hdR_an : ∀ a b : Index, AnalyticAt ℂ (fun p : Point × ℂ => dR_rad p a b) (0, 0) := fun a b =>
    Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      ((j6_coordPartial_analyticAt (hRan 0 h0ρ a b) c).comp_of_eq hsmul_an (by simp)).mul
        (((ContinuousLinearMap.proj c : Point →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ Point ℂ)).analyticAt _)
  have hN_an : ∀ a b : Index, AnalyticAt ℂ (fun p : Point × ℂ => N_rad p a b) (0, 0) := fun a b =>
    (Finset.analyticAt_fun_sum Finset.univ fun c _ => (hdR_an a c).mul (hRinv_comp_an c b)).neg
  have hU_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun p : Point × ℂ => SpinConnectionAlgebra.alpha (N_rad p) a b) (0, 0) :=
    fun a b => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hN_an (a, r) (b, r))
  have hV_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun p : Point × ℂ => SpinConnectionAlgebra.beta (N_rad p) a b) (0, 0) :=
    fun a b => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun r _ => hN_an (r, a) (r, b))
  have hΓ_an : ∀ i j : Fin 4, AnalyticAt ℂ (fun p : Point × ℂ => Γ_rad p i j) (0, 0) :=
    j6_analyticAt_block4 hU_an (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const) hV_an
  rcases hj2.1.1 (0 : Point) Γ_rad hΓ_an with ⟨G, r_ode, ⟨hr_ode, hG_an, hG_init, hG_ode⟩, _, _⟩
  let r₁ : ℝ := min r_ode (min ρ 1) / 2
  have hr₁_pos : 0 < r₁ := div_pos (lt_min hr_ode (lt_min hρ zero_lt_one)) (by norm_num)
  have hr₁_lt_ode : r₁ < r_ode := by
    have hle := min_le_left r_ode (min ρ 1); change min r_ode (min ρ 1) / 2 < r_ode; linarith only [hle, hr_ode]
  have hr₁_lt_ρ : r₁ < ρ := by
    have hle := (min_le_right r_ode (min ρ 1)).trans (min_le_left ρ 1); change min r_ode (min ρ 1) / 2 < ρ; linarith only [hle, hρ]
  have hr₁_lt_one : r₁ < 1 := by
    have hle := (min_le_right r_ode (min ρ 1)).trans (min_le_right ρ 1); change min r_ode (min ρ 1) / 2 < 1; linarith only [hle]
  have hsmul_mem : ∀ (q : Point) (s : ℂ), ‖q‖ < r₁ → ‖s‖ < r₁ → s • q ∈ Metric.ball (0 : Point) ρ := by
    intro q s hq hs
    rw [Metric.mem_ball, dist_zero_right, norm_smul]
    calc ‖s‖ * ‖q‖ < r₁ * r₁ := mul_lt_mul'' hs hq (norm_nonneg _) (norm_nonneg _)
      _ ≤ 1 * ρ := mul_le_mul hr₁_lt_one.le hr₁_lt_ρ.le hr₁_pos.le zero_le_one
      _ = ρ := one_mul ρ
  have hp_mem : ∀ (q : Point) (s : ℂ), ‖q‖ < r₁ → ‖s‖ < r₁ →
      (q, s) ∈ Metric.ball ((0 : Point), (0 : ℂ)) r_ode := by
    intro q s hq hs
    rw [Metric.mem_ball]; change dist (q, s) 0 < r_ode; rw [dist_zero_right, Prod.norm_def]
    exact max_lt (hq.trans hr₁_lt_ode) (hs.trans hr₁_lt_ode)
  have hN_skew : ∀ (q : Point) (s : ℂ), ‖q‖ < r₁ → ‖s‖ < r₁ → SpinConnectionAlgebra.EtaSkew (N_rad (q, s)) := by
    intro q s hq hs
    have hsq : s • q ∈ Metric.ball (0 : Point) ρ := hsmul_mem q s hq hs
    have hdR_t : ∀ a b : Index, HasDerivAt (fun u : ℂ => R (u • q) a b) (dR_rad (q, s) a b) s := by
      intro a b
      simpa [dR_rad] using j6_hasDerivAt_comp_point (hRan (s • q) hsq a b) ((hasDerivAt_id s).smul_const q)
    have hGram_der : ∀ i j : Index,
        ((dR_rad (q, s)).transpose * FixedTangent.metric * R (s • q) +
          (R (s • q)).transpose * FixedTangent.metric * dR_rad (q, s)) i j = 0 := by
      intro i j
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
        HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
          ((hdR_t a i).const_mul (FixedTangent.metric a b)).fun_mul (hdR_t b j)))
      have hev : (fun u : ℂ => ∑ a : Index, ∑ b : Index,
          FixedTangent.metric a b * R (u • q) a i * R (u • q) b j) =ᶠ[𝓝 s]
          fun _ => FixedTangent.metric i j := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show s ∈ Metric.ball (0 : ℂ) r₁ by
          simpa only [Metric.mem_ball, dist_zero_right] using hs)] with u hu
        have hu' : ‖u‖ < r₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hu
        have hG := congrArg (fun M : Matrix Index Index ℂ => M i j) (hRorth (u • q) (hsmul_mem q u hq hu'))
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at hG
        rw [Finset.sum_comm] at hG
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hG
      have hz := (hsum.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s (FixedTangent.metric i j))
      have hLHS : ((dR_rad (q, s)).transpose * FixedTangent.metric * R (s • q) +
          (R (s • q)).transpose * FixedTangent.metric * dR_rad (q, s)) i j =
          ∑ a : Index, ∑ b : Index,
            ((FixedTangent.metric a b * dR_rad (q, s) a i) * R (s • q) b j +
              (FixedTangent.metric a b * R (s • q) a i) * dR_rad (q, s) b j) := by
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
          Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hLHS]; exact hz
    have hMat0 : (dR_rad (q, s)).transpose * FixedTangent.metric * R (s • q) +
        (R (s • q)).transpose * FixedTangent.metric * dR_rad (q, s) = 0 := Matrix.ext hGram_der
    have hRu : IsUnit (R (s • q)).det := isUnit_iff_ne_zero.mpr (hRdet (s • q) hsq)
    have hRmul : R (s • q) * (R (s • q))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRu
    have hRtmul : ((R (s • q))⁻¹).transpose * (R (s • q)).transpose = 1 := by
      rw [← Matrix.transpose_mul, hRmul, Matrix.transpose_one]
    have hNMat : (N_rad (q, s)).transpose * FixedTangent.metric + FixedTangent.metric * N_rad (q, s) = 0 := by
      have hconj := congrArg (fun M : Matrix Index Index ℂ =>
        -(((R (s • q))⁻¹).transpose * M * (R (s • q))⁻¹)) hMat0
      simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero] at hconj
      have hR1 : -(((R (s • q))⁻¹).transpose *
          ((dR_rad (q, s)).transpose * FixedTangent.metric * R (s • q) +
            (R (s • q)).transpose * FixedTangent.metric * dR_rad (q, s)) * (R (s • q))⁻¹) =
          (N_rad (q, s)).transpose * FixedTangent.metric + FixedTangent.metric * N_rad (q, s) := by
        simp only [N_rad, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.mul_add, Matrix.add_mul, neg_add, Matrix.mul_assoc]
        have hA : ((R (s • q))⁻¹).transpose * ((dR_rad (q, s)).transpose * (FixedTangent.metric * (R (s • q) * (R (s • q))⁻¹))) =
            ((R (s • q))⁻¹).transpose * ((dR_rad (q, s)).transpose * FixedTangent.metric) := by
          rw [hRmul, Matrix.mul_one]
        have hB : ((R (s • q))⁻¹).transpose * ((R (s • q)).transpose * (FixedTangent.metric * (dR_rad (q, s) * (R (s • q))⁻¹))) =
            FixedTangent.metric * (dR_rad (q, s) * (R (s • q))⁻¹) := by
          rw [← Matrix.mul_assoc ((R (s • q))⁻¹).transpose, hRtmul, Matrix.one_mul]
        rw [hA, hB]
      rw [← hR1]; exact hconj
    intro i j
    have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) hNMat
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      mul_comm (N_rad (q, s) _ i)] using hij
  let blkA : Point → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q s i j =>
    G (q, s) (Fin.castAdd 2 i) (Fin.castAdd 2 j)
  let blkB : Point → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q s i j =>
    G (q, s) (Fin.natAdd 2 i) (Fin.natAdd 2 j)
  have hAB_props : ∀ (q : Point) (s : ℂ), ‖q‖ < r₁ → ‖s‖ < r₁ →
      (blkA q s).det = 1 ∧ (blkB q s).det = 1 ∧
      (Matrix.of fun i j : Index => blkA q s i.1 j.1 * blkB q s i.2 j.2) = R (s • q) := by
    intro q s hq hs
    have hA0 : blkA q 0 = 1 := by
      ext i j
      have h0 := hG_init (q, 0) (hp_mem q 0 hq (by simpa only [norm_zero] using hr₁_pos))
      simp only [blkA, h0, Matrix.one_apply, Fin.castAdd_inj]
    have hB0 : blkB q 0 = 1 := by
      ext i j
      have h0 := hG_init (q, 0) (hp_mem q 0 hq (by simpa only [norm_zero] using hr₁_pos))
      simp only [blkB, h0, Matrix.one_apply, Fin.natAdd_inj]
    have hA_der : ∀ u ∈ Metric.ball (0 : ℂ) r₁, ∀ i j : Fin 2,
        HasDerivAt (fun t => blkA q t i j) (-(SpinConnectionAlgebra.alpha (N_rad (q, u)) * blkA q u) i j) u := by
      intro u hu i j
      have hu' : ‖u‖ < r₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hu
      have hd := hG_ode (q, u) (hp_mem q u hq hu') (Fin.castAdd 2 i) (Fin.castAdd 2 j)
      refine hd.congr_deriv ?_
      exact congrArg Neg.neg (j6_block4_diag_mul_topLeft _ _ (G (q, u)) i j)
    have hB_der : ∀ u ∈ Metric.ball (0 : ℂ) r₁, ∀ i j : Fin 2,
        HasDerivAt (fun t => blkB q t i j) (-(SpinConnectionAlgebra.beta (N_rad (q, u)) * blkB q u) i j) u := by
      intro u hu i j
      have hu' : ‖u‖ < r₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hu
      have hd := hG_ode (q, u) (hp_mem q u hq hu') (Fin.natAdd 2 i) (Fin.natAdd 2 j)
      refine hd.congr_deriv ?_
      exact congrArg Neg.neg (j6_block4_diag_mul_botRight _ _ (G (q, u)) i j)
    have hDetA : ∀ u ∈ Metric.ball (0 : ℂ) r₁, (blkA q u).det = 1 := by
      intro u hu
      have h0 := j6_const_of_hasDerivAt_zero (s0 := (0 : ℂ)) (convex_ball 0 r₁) (by simpa using hr₁_pos) hu
        (fun t ht => j6_hasDerivAt_det2_ode
          (SpinConnectionAlgebra.trace_alpha _ (hN_skew q t hq (by simpa only [Metric.mem_ball, dist_zero_right] using ht)))
          (hA_der t ht))
      rw [h0, hA0, Matrix.det_one]
    have hDetB : ∀ u ∈ Metric.ball (0 : ℂ) r₁, (blkB q u).det = 1 := by
      intro u hu
      have h0 := j6_const_of_hasDerivAt_zero (s0 := (0 : ℂ)) (convex_ball 0 r₁) (by simpa using hr₁_pos) hu
        (fun t ht => j6_hasDerivAt_det2_ode
          (SpinConnectionAlgebra.trace_beta _ (hN_skew q t hq (by simpa only [Metric.mem_ball, dist_zero_right] using ht)))
          (hB_der t ht))
      rw [h0, hB0, Matrix.det_one]
    let Minv : ℂ → Matrix Index Index ℂ := fun u i j => (blkA q u)⁻¹ i.1 j.1 * (blkB q u)⁻¹ i.2 j.2
    have hProdConst : ∀ u ∈ Metric.ball (0 : ℂ) r₁, ∀ i j : Index,
        (Minv u * R (u • q)) i j = (Minv 0 * R ((0 : ℂ) • q)) i j := by
      intro u hu i j
      refine j6_const_of_hasDerivAt_zero (f := fun w => (Minv w * R (w • q)) i j) (s0 := (0 : ℂ))
        (convex_ball 0 r₁) (by simpa using hr₁_pos) hu (fun t ht => ?_)
      have ht' : ‖t‖ < r₁ := by simpa only [Metric.mem_ball, dist_zero_right] using ht
      have hMinv_der := j6_vectorMatrix_inv_hasDerivAt
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) hDetA)
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) hDetB)
        (SpinConnectionAlgebra.trace_alpha _ (hN_skew q t hq ht'))
        (SpinConnectionAlgebra.trace_beta _ (hN_skew q t hq ht'))
        (hA_der t ht) (hB_der t ht)
      have hR_der : ∀ a b : Index, HasDerivAt (fun w => R (w • q) a b) (dR_rad (q, t) a b) t := fun a b => by
        simpa [dR_rad] using j6_hasDerivAt_comp_point (hRan (t • q) (hsmul_mem q t hq ht') a b) ((hasDerivAt_id t).smul_const q)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
        (hMinv_der i k).fun_mul (hR_der k j))
      refine hsum.congr_deriv ?_
      have hN_dec := (SpinConnectionAlgebra.decomposition _ (hN_skew q t hq ht')).symm
      have hRinvR : (R (t • q))⁻¹ * R (t • q) = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hRdet (t • q) (hsmul_mem q t hq ht')))
      have hMatZero : (Minv t * SpinConnectionAlgebra.tensorSum
          (SpinConnectionAlgebra.alpha (N_rad (q, t))) (SpinConnectionAlgebra.beta (N_rad (q, t)))) *
          R (t • q) + Minv t * dR_rad (q, t) = 0 := by
        rw [hN_dec]
        simp only [N_rad, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hRinvR, Matrix.mul_one,
          neg_add_cancel]
      have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) hMatZero
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply] at hij
      rw [Finset.sum_add_distrib]
      exact hij
    have hs_ball : s ∈ Metric.ball (0 : ℂ) r₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hs
    have h1inv2 : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by apply Matrix.inv_eq_right_inv; simp
    have hMinv0 : Minv 0 = 1 := by
      ext i j; rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
      simp only [Minv, hA0, hB0, h1inv2]
      exact j6_kron_one a a' b b'
    have hMinvR : Minv s * R (s • q) = 1 := by
      ext i j; rw [hProdConst s hs_ball i j, hMinv0, zero_smul, hR0, Matrix.one_mul]
    let M : Matrix Index Index ℂ := Matrix.of fun i j => blkA q s i.1 j.1 * blkB q s i.2 j.2
    have hMMinv : M * Minv s = 1 := by
      have hAu : blkA q s * (blkA q s)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (by rw [hDetA s hs_ball]; exact isUnit_one)
      have hBu : blkB q s * (blkB q s)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (by rw [hDetB s hs_ball]; exact isUnit_one)
      ext i j; rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hfact : (∑ x1 : Fin 2, ∑ x2 : Fin 2, M (a, a') (x1, x2) * Minv s (x1, x2) (b, b')) =
          (∑ x1 : Fin 2, blkA q s a x1 * (blkA q s)⁻¹ x1 b) *
          (∑ x2 : Fin 2, blkB q s a' x2 * (blkB q s)⁻¹ x2 b') := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
        simp only [M, Minv, Matrix.of_apply]; ring
      rw [hfact]
      have h1 : (∑ x1 : Fin 2, blkA q s a x1 * (blkA q s)⁻¹ x1 b) = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
        simpa [Matrix.mul_apply] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X a b) hAu
      have h2 : (∑ x2 : Fin 2, blkB q s a' x2 * (blkB q s)⁻¹ x2 b') = (1 : Matrix (Fin 2) (Fin 2) ℂ) a' b' := by
        simpa [Matrix.mul_apply] using congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X a' b') hBu
      rw [h1, h2]; exact j6_kron_one a a' b b'
    refine ⟨hDetA s hs_ball, hDetB s hs_ball, ?_⟩
    calc M = M * (Minv s * R (s • q)) := by rw [hMinvR, Matrix.mul_one]
      _ = (M * Minv s) * R (s • q) := by rw [Matrix.mul_assoc]
      _ = R (s • q) := by rw [hMMinv, Matrix.one_mul]
  let t₀ : ℝ := r₁ / 2
  have ht₀_pos : 0 < t₀ := half_pos hr₁_pos
  have ht₀_lt : t₀ < r₁ := half_lt_self hr₁_pos
  have ht₀_ne : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_pos.ne'
  let r_lift : ℝ := t₀ * r₁
  have hr_lift_pos : 0 < r_lift := mul_pos ht₀_pos hr₁_pos
  have hr_lift_le : r_lift ≤ ρ := by
    have h1 : t₀ ≤ 1 := (ht₀_lt.trans hr₁_lt_one).le
    calc t₀ * r₁ ≤ 1 * ρ := mul_le_mul h1 hr₁_lt_ρ.le hr₁_pos.le zero_le_one
      _ = ρ := one_mul ρ
  have hq_norm : ∀ y ∈ Metric.ball (0 : Point) r_lift, ‖((t₀ : ℂ)⁻¹) • y‖ < r₁ := by
    intro y hy
    have hy' : ‖y‖ < t₀ * r₁ := by simpa only [Metric.mem_ball, dist_zero_right, r_lift] using hy
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le,
      inv_mul_lt_iff₀ ht₀_pos]
    exact hy'
  have ht₀_norm : ‖(t₀ : ℂ)‖ < r₁ := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le] using ht₀_lt
  classical
  let S : Point → FullSpinGroup.Spin := fun y =>
    if hy : y ∈ Metric.ball (0 : Point) r_lift then
      (⟨blkA (((t₀ : ℂ)⁻¹) • y) (t₀ : ℂ), (hAB_props _ _ (hq_norm y hy) ht₀_norm).1⟩,
       ⟨blkB (((t₀ : ℂ)⁻¹) • y) (t₀ : ℂ), (hAB_props _ _ (hq_norm y hy) ht₀_norm).2.1⟩)
    else 1
  have h0_lift : (0 : Point) ∈ Metric.ball (0 : Point) r_lift := Metric.mem_ball_self hr_lift_pos
  have hS0 : S 0 = 1 := by
    have hN0 : ∀ u : ℂ, N_rad (0, u) = 0 := by
      intro u
      have hd0 : dR_rad (0, u) = 0 := by
        ext a b; simp only [dR_rad, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Matrix.zero_apply]
      simp only [N_rad, hd0, Matrix.zero_mul, neg_zero]
    have hΓ0 : ∀ u : ℂ, Γ_rad (0, u) = 0 := fun u => by
      have hα0 : SpinConnectionAlgebra.alpha (0 : Matrix Index Index ℂ) = 0 := by
        ext p q; simp only [SpinConnectionAlgebra.alpha, Matrix.zero_apply, Finset.sum_const_zero, mul_zero]
      have hβ0 : SpinConnectionAlgebra.beta (0 : Matrix Index Index ℂ) = 0 := by
        ext p q; simp only [SpinConnectionAlgebra.beta, Matrix.zero_apply, Finset.sum_const_zero, mul_zero]
      simp only [Γ_rad, hN0 u, hα0, hβ0, j6_block4_zero]
    have hA0_eq : blkA 0 (t₀ : ℂ) = 1 := by
      ext i j
      have h0 : blkA 0 0 i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
        have hi := hG_init (0, 0) (hp_mem 0 0 (by simpa only [norm_zero] using hr₁_pos) (by simpa only [norm_zero] using hr₁_pos))
        simp only [blkA, hi, Matrix.one_apply, Fin.castAdd_inj]
      rw [← h0]
      refine j6_const_of_hasDerivAt_zero (f := fun u => blkA 0 u i j) (s0 := (0 : ℂ)) (convex_ball 0 r₁)
        (Metric.mem_ball_self hr₁_pos)
        (show (t₀ : ℂ) ∈ Metric.ball (0 : ℂ) r₁ by simpa only [Metric.mem_ball, dist_zero_right] using ht₀_norm) (fun u hu => ?_)
      have hu' : ‖u‖ < r₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hu
      have hd := hG_ode (0, u) (hp_mem 0 u (by simpa only [norm_zero] using hr₁_pos) hu') (Fin.castAdd 2 i) (Fin.castAdd 2 j)
      refine hd.congr_deriv ?_
      simp only [hΓ0 u, Matrix.zero_mul, neg_zero, Matrix.zero_apply]
    have hB0_eq : blkB 0 (t₀ : ℂ) = 1 := by
      ext i j
      have h0 : blkB 0 0 i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
        have hi := hG_init (0, 0) (hp_mem 0 0 (by simpa only [norm_zero] using hr₁_pos) (by simpa only [norm_zero] using hr₁_pos))
        simp only [blkB, hi, Matrix.one_apply, Fin.natAdd_inj]
      rw [← h0]
      refine j6_const_of_hasDerivAt_zero (f := fun u => blkB 0 u i j) (s0 := (0 : ℂ)) (convex_ball 0 r₁)
        (Metric.mem_ball_self hr₁_pos)
        (show (t₀ : ℂ) ∈ Metric.ball (0 : ℂ) r₁ by simpa only [Metric.mem_ball, dist_zero_right] using ht₀_norm) (fun u hu => ?_)
      have hu' : ‖u‖ < r₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hu
      have hd := hG_ode (0, u) (hp_mem 0 u (by simpa only [norm_zero] using hr₁_pos) hu') (Fin.natAdd 2 i) (Fin.natAdd 2 j)
      refine hd.congr_deriv ?_
      simp only [hΓ0 u, Matrix.zero_mul, neg_zero, Matrix.zero_apply]
    have hS0_val : S 0 = (⟨blkA 0 (t₀ : ℂ), (hAB_props _ _ (by simpa using hq_norm 0 h0_lift) ht₀_norm).1⟩,
        ⟨blkB 0 (t₀ : ℂ), (hAB_props _ _ (by simpa using hq_norm 0 h0_lift) ht₀_norm).2.1⟩) := by
      simp only [S, h0_lift, ↓reduceDIte, smul_zero]
    apply Prod.ext <;> apply Subtype.ext <;> simp [hS0_val, hA0_eq, hB0_eq]
  refine ⟨r_lift, S, hr_lift_pos, hr_lift_le, hS0, fun y hy => ⟨?_, fun a b => ⟨?_, ?_⟩⟩⟩
  · have hsm : (t₀ : ℂ) • (((t₀ : ℂ)⁻¹) • y) = y := by rw [smul_smul, mul_inv_cancel₀ ht₀_ne, one_smul]
    have hvec := (hAB_props _ _ (hq_norm y hy) ht₀_norm).2.2
    rw [hsm] at hvec
    ext i j
    have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) hvec
    change (S y).1.val i.1 j.1 * (S y).2.val i.2 j.2 = R y i j
    simp only [S, hy, ↓reduceDIte]
    simpa using hij
  · have hEv : (fun x => (S x).1.val a b) =ᶠ[𝓝 y] fun x => blkA (((t₀ : ℂ)⁻¹) • x) (t₀ : ℂ) a b :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun x hx => by
        simp only [S, hx, ↓reduceDIte]
    have haff : AnalyticAt ℂ (fun x : Point => (((t₀ : ℂ)⁻¹) • x, (t₀ : ℂ))) y :=
      ((((t₀ : ℂ)⁻¹) • ContinuousLinearMap.id ℂ Point).analyticAt y).prod analyticAt_const
    exact ((hG_an (Fin.castAdd 2 a) (Fin.castAdd 2 b) _ (hp_mem _ _ (hq_norm y hy) ht₀_norm)).comp_of_eq haff rfl).congr hEv.symm
  · have hEv : (fun x => (S x).2.val a b) =ᶠ[𝓝 y] fun x => blkB (((t₀ : ℂ)⁻¹) • x) (t₀ : ℂ) a b :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun x hx => by
        simp only [S, hx, ↓reduceDIte]
    have haff : AnalyticAt ℂ (fun x : Point => (((t₀ : ℂ)⁻¹) • x, (t₀ : ℂ))) y :=
      ((((t₀ : ℂ)⁻¹) • ContinuousLinearMap.id ℂ Point).analyticAt y).prod analyticAt_const
    exact ((hG_an (Fin.natAdd 2 a) (Fin.natAdd 2 b) _ (hp_mem _ _ (hq_norm y hy) ht₀_norm)).comp_of_eq haff rfl).congr hEv.symm

private theorem j6_isometry_christoffel_law
    {g₁ g₂ : MetricField} {Φ : Point → Point} {x : Point}
    (hΦ : AnalyticAt ℂ Φ x)
    (hg₂_an : ∀ p q, AnalyticAt ℂ (fun y => g₂ y p q) (Φ x))
    (hg₂_sym : ∀ᶠ y in 𝓝 (Φ x), ∀ p q, g₂ y p q = g₂ y q p)
    (hpb : ActualNonlinearMetricPullback.pullback Φ g₂ =ᶠ[𝓝 x] g₁)
    (hg₁_det : (g₁ x).det ≠ 0) (a p b : Index) :
    (∑ m : Index, ActualNonlinearMetricPullback.jacobian Φ x p m *
      connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x a b m) =
      coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian Φ y p b) x +
        ∑ r : Index, ∑ q : Index,
          connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ x) q r p *
            ActualNonlinearMetricPullback.jacobian Φ x q a *
            ActualNonlinearMetricPullback.jacobian Φ x r b := by
  have hd : (ActualNonlinearMetricPullback.pullback Φ g₂ x).det ≠ 0 := by
    rw [hpb.self_of_nhds]; exact hg₁_det
  have hLC := ActualLCTransformation.LC_coordinate_formula Φ g₂ x hΦ hg₂_an hg₂_sym hd a p b
  have hmf : metricFirst (ActualNonlinearMetricPullback.pullback Φ g₂) x = metricFirst g₁ x := by
    funext a' b' c'
    exact j6_coordPartial_congr (hpb.mono fun y hy => congrFun (congrFun hy b') c') a'
  have hceq : ∀ m : Index,
      connection (ActualNonlinearMetricPullback.pullback Φ g₂)
        (fun y => (ActualNonlinearMetricPullback.pullback Φ g₂ y)⁻¹) x a b m =
      connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) x a b m := by
    intro m
    simp [connection, ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, hmf, hpb.self_of_nhds]
  simpa only [hceq] using hLC

private theorem j6_isometry_geodesic_pushforward
    (h42uniq : T_4_2_geodesic_unique)
    {g₁ g₂ : MetricField} {Φ : Point → Point} {D : Set ℂ} {ρ₂ : ℝ}
    {f₁ f₂ : ℂ → Point}
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (h0D : (0 : ℂ) ∈ D)
    (hg₂_reg : ∀ y : Point, ‖y‖ < ρ₂ →
      (∀ a b, AnalyticAt ℂ (fun x => g₂ x a b) y) ∧
      (∀ a b, g₂ y a b = g₂ y b a) ∧ (g₂ y).det ≠ 0)
    (hf₁_diff : DifferentiableOn ℂ f₁ D) (hf₂_diff : DifferentiableOn ℂ f₂ D)
    (hf₁_geo : ∀ t ∈ D,
      AnalyticAt ℂ Φ (f₁ t) ∧
      ActualNonlinearMetricPullback.pullback Φ g₂ =ᶠ[𝓝 (f₁ t)] g₁ ∧
      (g₁ (f₁ t)).det ≠ 0 ∧ ‖Φ (f₁ t)‖ < ρ₂ ∧
      HasDerivAt (deriv f₁) (-christoffelAction g₁ (f₁ t) (deriv f₁ t) (deriv f₁ t)) t)
    (hf₂_geo : ∀ t ∈ D, ‖f₂ t‖ < ρ₂ ∧
      HasDerivAt (deriv f₂) (-christoffelAction g₂ (f₂ t) (deriv f₂ t) (deriv f₂ t)) t)
    (hInit0 : Φ (f₁ 0) = f₂ 0)
    (hInit1 : (ActualNonlinearMetricPullback.jacobian Φ (f₁ 0)).mulVec (deriv f₁ 0) = deriv f₂ 0) :
    Set.EqOn (fun t => Φ (f₁ t)) f₂ D := by
  have hcomp_d : ∀ t ∈ D, HasDerivAt (fun s => Φ (f₁ s))
      ((ActualNonlinearMetricPullback.jacobian Φ (f₁ t)).mulVec (deriv f₁ t)) t := by
    intro t ht
    have h1 := ((hf₁_geo t ht).1.differentiableAt.hasFDerivAt).comp_hasDerivAt t
      ((hf₁_diff t ht).differentiableAt (hD_open.mem_nhds ht)).hasDerivAt
    rwa [← j6_jacobian_mulVec] at h1
  have hcomp_diff : DifferentiableOn ℂ (fun s => Φ (f₁ s)) D :=
    fun t ht => (hcomp_d t ht).differentiableAt.differentiableWithinAt
  refine h42uniq g₂ ρ₂ D (fun s => Φ (f₁ s)) f₂ 0
    (fun y hy => ⟨(hg₂_reg y hy).1, (hg₂_reg y hy).2.2⟩)
    hD_open hD_conn h0D hcomp_diff hf₂_diff ?_ hf₂_geo hInit0 ?_
  · intro t ht
    rcases hf₁_geo t ht with ⟨hΦt, hpbt, hdet1, hΦρ, hf₁dd⟩
    refine ⟨hΦρ, ?_⟩
    apply j6_hasDerivAt_pi.mpr
    intro p
    have hev : (fun s => deriv (fun u => Φ (f₁ u)) s p) =ᶠ[𝓝 t]
        fun s => ∑ b : Index, ActualNonlinearMetricPullback.jacobian Φ (f₁ s) p b * deriv f₁ s b :=
      Filter.eventually_of_mem (hD_open.mem_nhds ht) fun s hs => by
        dsimp only; rw [(hcomp_d s hs).deriv]; rfl
    have hf₁_t : HasDerivAt f₁ (deriv f₁ t) t :=
      ((hf₁_diff t ht).differentiableAt (hD_open.mem_nhds ht)).hasDerivAt
    have hJ_der : ∀ b : Index, HasDerivAt (fun s => ActualNonlinearMetricPullback.jacobian Φ (f₁ s) p b)
        (∑ a : Index, coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian Φ y p b) (f₁ t) *
          deriv f₁ t a) t := fun b =>
      j6_hasDerivAt_comp_point (j6_jacobian_analyticAt hΦt p b) hf₁_t
    have hv_der : ∀ b : Index, HasDerivAt (fun s => deriv f₁ s b)
        (-christoffelAction g₁ (f₁ t) (deriv f₁ t) (deriv f₁ t) b) t :=
      fun b => (j6_hasDerivAt_pi.mp hf₁dd) b
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => (hJ_der b).fun_mul (hv_der b))
    refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
    have hg₂_sym : ∀ᶠ y in 𝓝 (Φ (f₁ t)), ∀ a b, g₂ y a b = g₂ y b a :=
      Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : Point)) (ε := ρ₂)).mem_nhds
          (by simpa only [Metric.mem_ball, dist_zero_right] using hΦρ))
        fun y hy => (hg₂_reg y (by simpa only [Metric.mem_ball, dist_zero_right] using hy)).2.1
    rw [(hcomp_d t ht).deriv]
    simp only [Pi.neg_apply, christoffelAction, Matrix.mulVec, dotProduct, mul_neg, Finset.mul_sum,
      Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have h1 : (∑ b : Index, ∑ a : Index,
        coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian Φ y p b) (f₁ t) *
          deriv f₁ t a * deriv f₁ t b) +
        -(∑ m : Index, ∑ a : Index, ∑ b : Index,
          ActualNonlinearMetricPullback.jacobian Φ (f₁ t) p m *
            (connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) (f₁ t) a b m *
              deriv f₁ t a * deriv f₁ t b)) =
        -(∑ a : Index, ∑ b : Index,
          (∑ r : Index, ∑ q : Index,
            connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ (f₁ t)) q r p *
              ActualNonlinearMetricPullback.jacobian Φ (f₁ t) q a *
              ActualNonlinearMetricPullback.jacobian Φ (f₁ t) r b) *
            deriv f₁ t a * deriv f₁ t b) := by
      have hswap1 : (∑ b : Index, ∑ a : Index,
          coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian Φ y p b) (f₁ t) *
            deriv f₁ t a * deriv f₁ t b) =
          ∑ a : Index, ∑ b : Index,
            coordPartial a (fun y => ActualNonlinearMetricPullback.jacobian Φ y p b) (f₁ t) *
              deriv f₁ t a * deriv f₁ t b := Finset.sum_comm
      have hswap2 : (∑ m : Index, ∑ a : Index, ∑ b : Index,
          ActualNonlinearMetricPullback.jacobian Φ (f₁ t) p m *
            (connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) (f₁ t) a b m *
              deriv f₁ t a * deriv f₁ t b)) =
          ∑ a : Index, ∑ b : Index,
            (∑ m : Index, ActualNonlinearMetricPullback.jacobian Φ (f₁ t) p m *
              connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) (f₁ t) a b m) *
              deriv f₁ t a * deriv f₁ t b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hswap1, hswap2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hLC := j6_isometry_christoffel_law hΦt (hg₂_reg (Φ (f₁ t)) hΦρ).1 hg₂_sym hpbt hdet1 a p b
      rw [hLC]; ring
    rw [h1]
    congr 1
    simp only [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext a; arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := Finset.univ)]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => by ring
  · rw [(hcomp_d 0 h0D).deriv, hInit1]

private theorem j6_isometry_spin_deriv_data
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    {S_Φ : Point → FullSpinGroup.Spin} {γ : ℂ → Point} {T₁ : ℝ}
    (hγ_diff : DifferentiableOn ℂ γ (Metric.ball (0 : ℂ) T₁))
    (hSan_all : ∀ t ∈ Metric.ball (0 : ℂ) T₁, ∀ a b : Fin 2,
      AnalyticAt ℂ (fun z => (S_Φ z).1.val a b) (γ t) ∧
      AnalyticAt ℂ (fun z => (S_Φ z).2.val a b) (γ t)) :
    ∀ t ∈ Metric.ball (0 : ℂ) T₁,
      let L : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s => i3FullSpinMatrix (S_Φ (γ s))
      let dA : Matrix (Fin 2) (Fin 2) ℂ := fun a b => deriv (fun s => (S_Φ (γ s)).1.val a b) t
      let dB : Matrix (Fin 2) (Fin 2) ℂ := fun a b => deriv (fun s => (S_Φ (γ s)).2.val a b) t
      let dL : Matrix (Fin 4) (Fin 4) ℂ := fun i j => deriv (fun s => L s i j) t
      (∀ a b : Fin 2, HasDerivAt (fun s => (S_Φ (γ s)).1.val a b) (dA a b) t ∧
        HasDerivAt (fun s => (S_Φ (γ s)).2.val a b) (dB a b) t) ∧
      (∀ i j : Fin 4, HasDerivAt (fun s => L s i j) (dL i j) t) ∧
      dL * (L t)⁻¹ = i3Block4 (dA * ((S_Φ (γ t)).1.val)⁻¹) 0 0
        (-(dB * ((S_Φ (γ t)).2.val)⁻¹).transpose) ∧
      SpinConnectionAlgebra.TraceFree (dA * ((S_Φ (γ t)).1.val)⁻¹) ∧
      SpinConnectionAlgebra.TraceFree (dB * ((S_Φ (γ t)).2.val)⁻¹) := by
  intro t ht
  dsimp only
  let L : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun s => i3FullSpinMatrix (S_Φ (γ s))
  let dA : Matrix (Fin 2) (Fin 2) ℂ := fun a b => deriv (fun s => (S_Φ (γ s)).1.val a b) t
  let dB : Matrix (Fin 2) (Fin 2) ℂ := fun a b => deriv (fun s => (S_Φ (γ s)).2.val a b) t
  let dL : Matrix (Fin 4) (Fin 4) ℂ := fun i j => deriv (fun s => L s i j) t
  have hγt : DifferentiableAt ℂ γ t := (hγ_diff t ht).differentiableAt (Metric.isOpen_ball.mem_nhds ht)
  have hSan := hSan_all t ht
  have hAd : ∀ a b : Fin 2, HasDerivAt (fun s => (S_Φ (γ s)).1.val a b) (dA a b) t := fun a b =>
    (((hSan a b).1.differentiableAt).comp t hγt).hasDerivAt
  have hBd : ∀ a b : Fin 2, HasDerivAt (fun s => (S_Φ (γ s)).2.val a b) (dB a b) t := fun a b =>
    (((hSan a b).2.differentiableAt).comp t hγt).hasDerivAt
  have hL_eq : ∀ s : ℂ, L s = i3Block4 (S_Φ (γ s)).1.val 0 0
      (i3Adjugate2 (S_Φ (γ s)).2.val).transpose := by
    intro s
    have hBinv : ((S_Φ (γ s)).2⁻¹ : FullSpinGroup.Factor).val =
        i3Adjugate2 (S_Φ (γ s)).2.val :=
      (j6_sl2_val_inv (S_Φ (γ s)).2).trans (j6_sl2_inv_eq_adj (S_Φ (γ s)).2.det_coe)
    change i3Block4 (S_Φ (γ s)).1.val 0 0
        (((S_Φ (γ s)).2⁻¹ : FullSpinGroup.Factor).val).transpose = _
    rw [hBinv]
  have hBinv_der : ∀ a b : Fin 2, HasDerivAt (fun s => (i3Adjugate2 (S_Φ (γ s)).2.val).transpose a b)
      ((-(dB * ((S_Φ (γ t)).2.val)⁻¹).transpose * (i3Adjugate2 (S_Φ (γ t)).2.val).transpose) a b) t := by
    have hBdet_t := (S_Φ (γ t)).2.det_coe
    have hBinv_eq : ((S_Φ (γ t)).2.val)⁻¹ = i3Adjugate2 (S_Φ (γ t)).2.val :=
      j6_sl2_inv_eq_adj hBdet_t
    have hB_t_an : ∀ a b : Fin 2, AnalyticAt ℂ (fun s => (S_Φ (γ s)).2.val a b) t := by
      have hγ_an : AnalyticAt ℂ γ t := hγ_diff.analyticAt (Metric.isOpen_ball.mem_nhds ht)
      exact fun a b => (hSan a b).2.comp hγ_an
    have hinvd := j6_hasDerivAt_mat_inv hB_t_an (by rw [hBdet_t]; exact one_ne_zero) hBd
    intro a b
    have hEq : (fun s => (i3Adjugate2 (S_Φ (γ s)).2.val).transpose a b) =
        fun s => ((S_Φ (γ s)).2.val)⁻¹ b a := by
      funext s; rw [Matrix.transpose_apply, j6_sl2_inv_eq_adj (S_Φ (γ s)).2.det_coe]
    rw [hEq]
    refine (hinvd b a).congr_deriv ?_
    rw [← hBinv_eq]
    have hM : -((S_Φ (γ t)).2.val)⁻¹ * dB * ((S_Φ (γ t)).2.val)⁻¹ =
        ((-(dB * ((S_Φ (γ t)).2.val)⁻¹).transpose) * (((S_Φ (γ t)).2.val)⁻¹).transpose).transpose := by
      simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
        Matrix.neg_mul, Matrix.mul_assoc]
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M b a) hM
    simpa only [Matrix.transpose_apply, Matrix.neg_mul, Matrix.neg_apply] using hab
  have hLd_spec : ∀ i j : Fin 4, HasDerivAt (fun s => L s i j)
      ((i3Block4 dA 0 0 (-(dB * ((S_Φ (γ t)).2.val)⁻¹).transpose *
        (i3Adjugate2 (S_Φ (γ t)).2.val).transpose)) i j) t := by
    intro i j
    simp_rw [hL_eq]
    exact j6_hasDerivAt_block4 hAd (fun _ _ => hasDerivAt_const t (0 : ℂ))
      (fun _ _ => hasDerivAt_const t (0 : ℂ)) hBinv_der i j
  have hdL_eq : dL = i3Block4 dA 0 0
      (-(dB * ((S_Φ (γ t)).2.val)⁻¹).transpose *
        (i3Adjugate2 (S_Φ (γ t)).2.val).transpose) := by
    ext i j; exact (hLd_spec i j).deriv
  have hLd : ∀ i j : Fin 4, HasDerivAt (fun s => L s i j) (dL i j) t := by
    rw [hdL_eq]; exact hLd_spec
  have hLinv : (L t)⁻¹ = i3Block4 ((S_Φ (γ t)).1.val)⁻¹ 0 0 ((S_Φ (γ t)).2.val).transpose := by
    have h1 : (L t)⁻¹ = i3FullSpinMatrix (S_Φ (γ t))⁻¹ := by
      apply Matrix.inv_eq_right_inv
      exact (j6_i3a_inv_det hi3a (S_Φ (γ t))).1
    rw [h1]
    have hAinv : ((S_Φ (γ t)).1⁻¹ : FullSpinGroup.Factor).val = ((S_Φ (γ t)).1.val)⁻¹ :=
      j6_sl2_val_inv (S_Φ (γ t)).1
    simp [i3FullSpinMatrix, hAinv]
  have hMul : dL * (L t)⁻¹ = i3Block4 (dA * ((S_Φ (γ t)).1.val)⁻¹) 0 0
      (-(dB * ((S_Φ (γ t)).2.val)⁻¹).transpose) := by
    rw [hdL_eq, hLinv, j6_block4_diag_mul]
    have hBinv_t : i3Adjugate2 (S_Φ (γ t)).2.val = ((S_Φ (γ t)).2.val)⁻¹ :=
      (j6_sl2_inv_eq_adj (S_Φ (γ t)).2.det_coe).symm
    have hBtmul : (((S_Φ (γ t)).2.val)⁻¹).transpose * ((S_Φ (γ t)).2.val).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (by rw [(S_Φ (γ t)).2.det_coe]; exact isUnit_one),
        Matrix.transpose_one]
    rw [hBinv_t, Matrix.mul_assoc, hBtmul, Matrix.mul_one]
  have hTr_sl2 : ∀ (M : ℂ → FullSpinGroup.Factor) (dM : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ a b : Fin 2, HasDerivAt (fun s => (M s).val a b) (dM a b) t) →
      SpinConnectionAlgebra.TraceFree (dM * ((M t).val)⁻¹) := by
    intro M dM hMd
    have hdet0 := (((hMd 0 0).fun_mul (hMd 1 1)).fun_sub ((hMd 0 1).fun_mul (hMd 1 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ((Matrix.det_fin_two (M s).val).symm.trans (M s).det_coe).symm)
    have hz := hdet0.unique (hasDerivAt_const t (1 : ℂ))
    rw [j6_sl2_inv_eq_adj (M t).det_coe]
    simp only [SpinConnectionAlgebra.TraceFree, Matrix.mul_apply, i3Adjugate2, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hz
  exact ⟨fun a b => ⟨hAd a b, hBd a b⟩, hLd, hMul,
    hTr_sl2 (fun s => (S_Φ (γ s)).1) dA hAd,
    hTr_sl2 (fun s => (S_Φ (γ s)).2) dB hBd⟩


private theorem j6_isometry_moving_gauge_eq
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    {Λ : ℂ} {g₁ g₂ : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ}
    {Φ : Point → Point} {S_Φ : Point → FullSpinGroup.Spin}
    {γ₁ γ₂ : Point → Point → ℂ → Point}
    {R₁ R₂ T₁ T₂ : ℝ} {y₁ k₁ k₂ : Point} {lam : ℂ}
    (hg₁_reg : ∀ z : Point, ‖z‖ < R₁ →
      (∀ a b, AnalyticAt ℂ (fun x => g₁ x a b) z) ∧
      (∀ a b, g₁ z a b = g₁ z b a) ∧ (g₁ z).det ≠ 0)
    (hg₂_reg : ∀ z : Point, ‖z‖ < R₂ →
      (∀ a b, AnalyticAt ℂ (fun x => g₂ x a b) z) ∧
      (∀ a b, g₂ z a b = g₂ z b a) ∧ (g₂ z).det ≠ 0)
    (hRad₁ : IsRadialFrameOn g₁ R₁ F₁) (hRad₂ : IsRadialFrameOn g₂ R₂ F₂)
    (hγ₁_diff : DifferentiableOn ℂ (γ₁ y₁ k₁) (Metric.ball (0 : ℂ) T₁))
    (hγ₂_diff : DifferentiableOn ℂ (γ₂ (Φ y₁) k₂) (Metric.ball (0 : ℂ) T₂))
    (hS_diff : ∀ t ∈ Metric.ball (0 : ℂ) T₁,
      ‖γ₁ y₁ k₁ t‖ < R₁ ∧ ‖Φ (γ₁ y₁ k₁ t)‖ < R₂ ∧ ‖lam * t‖ < T₂ ∧
      Φ (γ₁ y₁ k₁ t) = γ₂ (Φ y₁) k₂ (lam * t) ∧
      AnalyticAt ℂ Φ (γ₁ y₁ k₁ t) ∧
      ActualNonlinearMetricPullback.pullback Φ g₂ =ᶠ[𝓝 (γ₁ y₁ k₁ t)] g₁ ∧
      (∀ a b : Fin 2, AnalyticAt ℂ (fun z => (S_Φ z).1.val a b) (γ₁ y₁ k₁ t) ∧
        AnalyticAt ℂ (fun z => (S_Φ z).2.val a b) (γ₁ y₁ k₁ t)) ∧
      FullSpinGroup.vectorMatrix (S_Φ (γ₁ y₁ k₁ t)) =
        (F₂ (Φ (γ₁ y₁ k₁ t)))⁻¹ * ActualNonlinearMetricPullback.jacobian Φ (γ₁ y₁ k₁ t) * F₁ (γ₁ y₁ k₁ t)) :
    let L : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => i3FullSpinMatrix (S_Φ (γ₁ y₁ k₁ t))
    let dL : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t i j => deriv (fun s => L s i j) t
    ∀ t ∈ Metric.ball (0 : ℂ) T₁,
      j6MovingGaugeConn L dL (fun s => j6EinsteinLTConn Λ g₁ F₁ (γ₁ y₁ k₁ s) (deriv (γ₁ y₁ k₁) s)) t =
        lam • j6EinsteinLTConn Λ g₂ F₂ (γ₂ (Φ y₁) k₂ (lam * t)) (deriv (γ₂ (Φ y₁) k₂) (lam * t)) := by
  intro L dL t ht
  let dA : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t a b =>
    deriv (fun s => (S_Φ (γ₁ y₁ k₁ s)).1.val a b) t
  let dB : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t a b =>
    deriv (fun s => (S_Φ (γ₁ y₁ k₁ s)).2.val a b) t
  rcases hS_diff t ht with ⟨hγ1R1, hΦR2, hlamT2, hPush, hΦan, hpb, _, hVec⟩
  rcases j6_isometry_spin_deriv_data hi3a hγ₁_diff (fun s hs => (hS_diff s hs).2.2.2.2.2.2.1) t ht with
    ⟨hABd, _, hdLL, hTrA, hTrB⟩
  let y := γ₁ y₁ k₁ t
  let v := deriv (γ₁ y₁ k₁) t
  let J := ActualNonlinearMetricPullback.jacobian Φ y
  let S := S_Φ y
  let R := FullSpinGroup.vectorMatrix S
  let A := S.1.val
  let B := S.2.val
  have hγ1_t : HasDerivAt (γ₁ y₁ k₁) v t :=
    ((hγ₁_diff t ht).differentiableAt (Metric.isOpen_ball.mem_nhds ht)).hasDerivAt
  have hΦγ_d : HasDerivAt (fun s => Φ (γ₁ y₁ k₁ s)) (J.mulVec v) t := by
    have h := hΦan.differentiableAt.hasFDerivAt.comp_hasDerivAt t hγ1_t
    rwa [← j6_jacobian_mulVec] at h
  have hγ2_d : HasDerivAt (fun s => γ₂ (Φ y₁) k₂ (lam * s)) (lam • deriv (γ₂ (Φ y₁) k₂) (lam * t)) t := by
    have hd2 : DifferentiableAt ℂ (γ₂ (Φ y₁) k₂) (lam * t) :=
      (hγ₂_diff (lam * t) (by simpa only [Metric.mem_ball, dist_zero_right] using hlamT2)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_zero_right] using hlamT2))
    have h := hd2.hasDerivAt.scomp t ((hasDerivAt_id' t).const_mul lam)
    simpa only [Function.comp_def, mul_one] using h
  have hJv_eq : J.mulVec v = lam • deriv (γ₂ (Φ y₁) k₂) (lam * t) := by
    have hev : (fun s => Φ (γ₁ y₁ k₁ s)) =ᶠ[𝓝 t] fun s => γ₂ (Φ y₁) k₂ (lam * s) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs => (hS_diff s hs).2.2.2.1
    exact (hΦγ_d.congr_of_eventuallyEq hev.symm).unique hγ2_d
  let ω₁ := j6FrameConn g₁ F₁ y v
  let ω₂ := j6FrameConn g₂ F₂ (Φ y) (J.mulVec v)
  let dR : Matrix Index Index ℂ := Matrix.of fun p q => deriv (fun s => FullSpinGroup.vectorMatrix (S_Φ (γ₁ y₁ k₁ s)) p q) t
  have hR_der : ∀ p q : Index, HasDerivAt (fun s => FullSpinGroup.vectorMatrix (S_Φ (γ₁ y₁ k₁ s)) p q) (dR p q) t ∧
      dR p q = dA t p.1 q.1 * B p.2 q.2 + A p.1 q.1 * dB t p.2 q.2 := by
    intro p q
    have h := (hABd p.1 q.1).1.fun_mul (hABd p.2 q.2).2
    have hd : dR p q = dA t p.1 q.1 * B p.2 q.2 + A p.1 q.1 * dB t p.2 q.2 := h.deriv
    exact ⟨hd ▸ h, hd⟩
  have hF1_det : (F₁ y).det ≠ 0 :=
    j6_frame_det_ne_zero (hRad₁.2 y (by simpa only [Metric.mem_ball, dist_zero_right] using hγ1R1)).2.1
  have hF2_det : (F₂ (Φ y)).det ≠ 0 :=
    j6_frame_det_ne_zero (hRad₂.2 (Φ y) (by simpa only [Metric.mem_ball, dist_zero_right] using hΦR2)).2.1
  have hF1_mul : F₁ y * (F₁ y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF1_det)
  have hF2_mul : F₂ (Φ y) * (F₂ (Φ y))⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF2_det)
  have hF2_mulL : (F₂ (Φ y))⁻¹ * F₂ (Φ y) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF2_det)
  have hJF1_eq : J * F₁ y = F₂ (Φ y) * R := by
    change J * F₁ y = F₂ (Φ y) * FullSpinGroup.vectorMatrix (S_Φ y)
    rw [hVec, ← Matrix.mul_assoc (F₂ (Φ y)), ← Matrix.mul_assoc (F₂ (Φ y)), hF2_mul, Matrix.one_mul]
  have hJF1_ev : ∀ᶠ s in 𝓝 t, ActualNonlinearMetricPullback.jacobian Φ (γ₁ y₁ k₁ s) * F₁ (γ₁ y₁ k₁ s) =
      F₂ (Φ (γ₁ y₁ k₁ s)) * FullSpinGroup.vectorMatrix (S_Φ (γ₁ y₁ k₁ s)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
    have h2 := (hS_diff s hs).2.1
    have hVec_s := (hS_diff s hs).2.2.2.2.2.2.2
    have hF2d := j6_frame_det_ne_zero (hRad₂.2 (Φ (γ₁ y₁ k₁ s)) (by simpa only [Metric.mem_ball, dist_zero_right] using h2)).2.1
    rw [hVec_s, ← Matrix.mul_assoc (F₂ _), ← Matrix.mul_assoc (F₂ _),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF2d), Matrix.one_mul]
  have hg₁_sym_ev : ∀ᶠ z in 𝓝 y, (1 / 2 : ℂ) • (g₁ z + (g₁ z).transpose) = g₁ z :=
    Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : Point)) (ε := R₁)).mem_nhds
        (by simpa only [Metric.mem_ball, dist_zero_right] using hγ1R1))
      fun z hz => by
        ext a b
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
        rw [(hg₁_reg z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)).2.1 b a]; ring
  have hg₂_sym_ev : ∀ᶠ z in 𝓝 (Φ y), (1 / 2 : ℂ) • (g₂ z + (g₂ z).transpose) = g₂ z :=
    Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : Point)) (ε := R₂)).mem_nhds
        (by simpa only [Metric.mem_ball, dist_zero_right] using hΦR2))
      fun z hz => by
        ext a b
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
        rw [(hg₂_reg z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)).2.1 b a]; ring
  have hg₂_sym_nhds : ∀ᶠ z in 𝓝 (Φ y), ∀ a b, g₂ z a b = g₂ z b a :=
    Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : Point)) (ε := R₂)).mem_nhds
        (by simpa only [Metric.mem_ball, dist_zero_right] using hΦR2))
      fun z hz => (hg₂_reg z (by simpa only [Metric.mem_ball, dist_zero_right] using hz)).2.1
  have hConn1_eq : ∀ a n m,
      connection (fun z => (1 / 2 : ℂ) • (g₁ z + (g₁ z).transpose))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => (1 / 2 : ℂ) • (g₁ z + (g₁ z).transpose))) y a n m =
      connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y a n m := by
    intro a n m
    have hmf : metricFirst (fun z => (1 / 2 : ℂ) • (g₁ z + (g₁ z).transpose)) y = metricFirst g₁ y := by
      funext a' b' c'; exact j6_coordPartial_congr (hg₁_sym_ev.mono fun z hz => congrFun (congrFun hz b') c') a'
    have h0 : (1 / 2 : ℂ) • (g₁ y + (g₁ y).transpose) = g₁ y := hg₁_sym_ev.self_of_nhds
    simp only [connection, CoordinateCurvature.lowerConnection,
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, hmf, h0]
  have hConn2_eq : ∀ a n m,
      connection (fun z => (1 / 2 : ℂ) • (g₂ z + (g₂ z).transpose))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => (1 / 2 : ℂ) • (g₂ z + (g₂ z).transpose))) (Φ y) a n m =
      connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ y) a n m := by
    intro a n m
    have hmf : metricFirst (fun z => (1 / 2 : ℂ) • (g₂ z + (g₂ z).transpose)) (Φ y) = metricFirst g₂ (Φ y) := by
      funext a' b' c'; exact j6_coordPartial_congr (hg₂_sym_ev.mono fun z hz => congrFun (congrFun hz b') c') a'
    have h0 : (1 / 2 : ℂ) • (g₂ (Φ y) + (g₂ (Φ y)).transpose) = g₂ (Φ y) := hg₂_sym_ev.self_of_nhds
    simp only [connection, CoordinateCurvature.lowerConnection,
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse, hmf, h0]
  have hω_rel : ω₂ * R + dR = R * ω₁ := by
    have hF2_cancel : F₂ (Φ y) * (ω₂ * R + dR) = F₂ (Φ y) * (R * ω₁) := by
      ext p k
      have hLHS_d : HasDerivAt (fun s => (ActualNonlinearMetricPullback.jacobian Φ (γ₁ y₁ k₁ s) * F₁ (γ₁ y₁ k₁ s)) p k)
          (∑ m : Index,
            ((∑ a : Index, coordPartial a (fun z => ActualNonlinearMetricPullback.jacobian Φ z p m) y * v a) * F₁ y m k +
              J p m * (∑ a : Index, coordPartial a (fun z => F₁ z m k) y * v a))) t := by
        simp only [Matrix.mul_apply]
        exact HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
          (j6_hasDerivAt_comp_point (j6_jacobian_analyticAt hΦan p m) hγ1_t).fun_mul
            (j6_hasDerivAt_comp_point ((hRad₁.2 y (by simpa only [Metric.mem_ball, dist_zero_right] using hγ1R1)).1 m k) hγ1_t)
      have hRHS_d : HasDerivAt (fun s => (F₂ (Φ (γ₁ y₁ k₁ s)) * FullSpinGroup.vectorMatrix (S_Φ (γ₁ y₁ k₁ s))) p k)
          (∑ m : Index,
            ((∑ a : Index, coordPartial a (fun z => F₂ z p m) (Φ y) * (J.mulVec v) a) * R m k +
              F₂ (Φ y) p m * dR m k)) t := by
        simp only [Matrix.mul_apply]
        exact HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
          (j6_hasDerivAt_comp_point ((hRad₂.2 (Φ y) (by simpa only [Metric.mem_ball, dist_zero_right] using hΦR2)).1 p m) hΦγ_d).fun_mul
            (hR_der m k).1
      have hDerEq := (hLHS_d.congr_of_eventuallyEq (hJF1_ev.mono fun s hs =>
        congrArg (fun M : Matrix Index Index ℂ => M p k) hs.symm)).unique hRHS_d
      have hL_exp : (F₂ (Φ y) * (ω₂ * R + dR)) p k =
          (∑ m : Index, ((∑ a : Index, coordPartial a (fun z => F₂ z p m) (Φ y) * (J.mulVec v) a) * R m k +
            F₂ (Φ y) p m * dR m k)) +
          ∑ q : Index, ∑ r : Index,
            connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ y) q r p *
              (J.mulVec v) q * (J * F₁ y) r k := by
        have hF2ω2 : F₂ (Φ y) * ω₂ = Matrix.of (fun p' m =>
            (∑ a : Index, (J.mulVec v) a * coordPartial a (fun z => F₂ z p' m) (Φ y)) +
            ∑ a : Index, ∑ n : Index,
              connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ y) a n p' *
                (J.mulVec v) a * F₂ (Φ y) n m) := by
          unfold ω₂ j6FrameConn
          rw [← Matrix.mul_assoc, hF2_mul, Matrix.one_mul]
          ext p' m; simp only [Matrix.of_apply, hConn2_eq]
        rw [Matrix.mul_add, ← Matrix.mul_assoc, hF2ω2, hJF1_eq]
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum]
        have hA : (∑ m : Index, ∑ a : Index, (J.mulVec v) a * coordPartial a (fun z => F₂ z p m) (Φ y) * R m k) =
            ∑ m : Index, ∑ a : Index, coordPartial a (fun z => F₂ z p m) (Φ y) * (J.mulVec v) a * R m k :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by ring
        have hB : (∑ m : Index, ∑ a : Index, ∑ n : Index,
            connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ y) a n p *
              (J.mulVec v) a * F₂ (Φ y) n m * R m k) =
            ∑ q : Index, ∑ r : Index, ∑ m : Index,
              connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ y) q r p *
                (J.mulVec v) q * (F₂ (Φ y) r m * R m k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hA, hB]
        abel
      have hR_exp : (F₂ (Φ y) * (R * ω₁)) p k =
          (∑ m : Index, J p m * (∑ a : Index, coordPartial a (fun z => F₁ z m k) y * v a)) +
          ∑ l : Index, ∑ a : Index, ∑ n : Index,
            J p l * connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y a n l *
              v a * F₁ y n k := by
        have hF1ω1 : F₁ y * ω₁ = Matrix.of (fun l k' =>
            (∑ a : Index, v a * coordPartial a (fun z => F₁ z l k') y) +
            ∑ a : Index, ∑ n : Index,
              connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y a n l *
                v a * F₁ y n k') := by
          unfold ω₁ j6FrameConn
          rw [← Matrix.mul_assoc, hF1_mul, Matrix.one_mul]
          ext l k'; simp only [Matrix.of_apply, hConn1_eq]
        rw [← Matrix.mul_assoc, ← hJF1_eq, Matrix.mul_assoc, hF1ω1]
        simp only [Matrix.mul_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun m _ =>
            Finset.sum_congr rfl fun a _ => by ring
        · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun n _ => by ring
      rw [hL_exp, ← hDerEq, hR_exp]
      rw [Finset.sum_add_distrib]
      have hC : (∑ m : Index, (∑ a : Index, coordPartial a (fun z => ActualNonlinearMetricPullback.jacobian Φ z p m) y * v a) * F₁ y m k) +
          (∑ q : Index, ∑ r : Index,
            connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ y) q r p *
              (J.mulVec v) q * (J * F₁ y) r k) =
          ∑ l : Index, ∑ a : Index, ∑ n : Index,
            J p l * connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y a n l *
              v a * F₁ y n k := by
        have h1 : (∑ m : Index, (∑ a : Index, coordPartial a (fun z => ActualNonlinearMetricPullback.jacobian Φ z p m) y * v a) * F₁ y m k) =
            ∑ a : Index, ∑ n : Index,
              coordPartial a (fun z => ActualNonlinearMetricPullback.jacobian Φ z p n) y * v a * F₁ y n k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.sum_mul]
        have h2 : (∑ q : Index, ∑ r : Index,
            connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ y) q r p *
              (J.mulVec v) q * (J * F₁ y) r k) =
            ∑ a : Index, ∑ n : Index,
              (∑ r : Index, ∑ q : Index,
                connection g₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₂) (Φ y) q r p *
                  J q a * J r n) * v a * F₁ y n k := by
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          conv_lhs =>
            arg 2; ext q; arg 2; ext r
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext q
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a; arg 2; ext q
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a; arg 2; ext n
            rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
        have h3 : (∑ l : Index, ∑ a : Index, ∑ n : Index,
            J p l * connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y a n l *
              v a * F₁ y n k) =
            ∑ a : Index, ∑ n : Index,
              (∑ l : Index, J p l * connection g₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g₁) y a n l) *
                v a * F₁ y n k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [Finset.sum_mul]
        rw [h1, h2, h3, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hLC := j6_isometry_christoffel_law hΦan (hg₂_reg (Φ y) hΦR2).1 hg₂_sym_nhds hpb (hg₁_reg y hγ1R1).2.2 a p n
        rw [hLC]; ring
      linear_combination hC
    calc ω₂ * R + dR = ((F₂ (Φ y))⁻¹ * F₂ (Φ y)) * (ω₂ * R + dR) := by rw [hF2_mulL, Matrix.one_mul]
      _ = (F₂ (Φ y))⁻¹ * (F₂ (Φ y) * (ω₂ * R + dR)) := by rw [Matrix.mul_assoc]
      _ = (F₂ (Φ y))⁻¹ * (F₂ (Φ y) * (R * ω₁)) := by rw [hF2_cancel]
      _ = ((F₂ (Φ y))⁻¹ * F₂ (Φ y)) * (R * ω₁) := by rw [Matrix.mul_assoc]
      _ = R * ω₁ := by rw [hF2_mulL, Matrix.one_mul]
  have hRinv : R⁻¹ = FullSpinGroup.vectorMatrix S⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← FullSpinGroup.vectorMatrix_mul, mul_inv_cancel, FullSpinGroup.vectorMatrix_one]
  have hRRinv : R * R⁻¹ = 1 := by
    rw [hRinv, ← FullSpinGroup.vectorMatrix_mul, mul_inv_cancel, FullSpinGroup.vectorMatrix_one]
  have hAinv_eq : (S.1⁻¹ : FullSpinGroup.Factor).val = A⁻¹ := j6_sl2_val_inv S.1
  have hBinv_eq : (S.2⁻¹ : FullSpinGroup.Factor).val = B⁻¹ := j6_sl2_val_inv S.2
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (by rw [S.1.det_coe]; exact isUnit_one)
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (by rw [S.2.det_coe]; exact isUnit_one)
  have hω₁_sk := hj6a.2.1 Λ g₁ F₁ R₁ y hγ1R1 hg₁_reg hRad₁ v
  let U₁ := SpinConnectionAlgebra.alpha ω₁
  let V₁ := SpinConnectionAlgebra.beta ω₁
  have hKronMul : ∀ (M₁ M₂ N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ),
      (Matrix.of fun i j : Index => M₁ i.1 j.1 * M₂ i.2 j.2) *
        (Matrix.of fun i j : Index => N₁ i.1 j.1 * N₂ i.2 j.2) =
      Matrix.of fun i j : Index => (M₁ * N₁) i.1 j.1 * (M₂ * N₂) i.2 j.2 := by
    intro M₁ M₂ N₁ N₂
    ext i j; rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
  have hTensorAsKron : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
      SpinConnectionAlgebra.tensorSum X Y =
        (Matrix.of fun i j : Index => X i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j.2) +
        (Matrix.of fun i j : Index => (1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 j.1 * Y i.2 j.2) := by
    intro X Y; ext i j; rcases i with ⟨a, a'⟩; rcases j with ⟨b, b'⟩
    simp [SpinConnectionAlgebra.tensorSum, Matrix.one_apply]
  have hRω1Rinv : R * ω₁ * R⁻¹ = SpinConnectionAlgebra.tensorSum (A * U₁ * A⁻¹) (B * V₁ * B⁻¹) := by
    have hR_kron : R = Matrix.of fun i j : Index => A i.1 j.1 * B i.2 j.2 := rfl
    have hRinv_kron : R⁻¹ = Matrix.of fun i j : Index => A⁻¹ i.1 j.1 * B⁻¹ i.2 j.2 := by
      rw [hRinv]; ext i j; simp [FullSpinGroup.vectorMatrix, hAinv_eq, hBinv_eq]
    dsimp only [ω₁]
    rw [hω₁_sk.2.2.2.1, hTensorAsKron, hTensorAsKron, Matrix.mul_add, Matrix.add_mul,
      hRinv_kron, hR_kron, hKronMul, hKronMul, hKronMul, hKronMul,
      Matrix.mul_one, Matrix.mul_one, hAAinv, hBBinv]
  have hdRRinv : dR * R⁻¹ = SpinConnectionAlgebra.tensorSum (dA t * A⁻¹) (dB t * B⁻¹) := by
    have hdR_kron : dR = (Matrix.of fun i j : Index => dA t i.1 j.1 * B i.2 j.2) +
        (Matrix.of fun i j : Index => A i.1 j.1 * dB t i.2 j.2) := by
      ext i j; exact (hR_der i j).2
    have hRinv_kron : R⁻¹ = Matrix.of fun i j : Index => A⁻¹ i.1 j.1 * B⁻¹ i.2 j.2 := by
      rw [hRinv]; ext i j; simp [FullSpinGroup.vectorMatrix, hAinv_eq, hBinv_eq]
    rw [hdR_kron, hTensorAsKron, Matrix.add_mul, hRinv_kron, hKronMul, hKronMul, hAAinv, hBBinv]
  have hω₂_eq : ω₂ = SpinConnectionAlgebra.tensorSum (A * U₁ * A⁻¹ - dA t * A⁻¹) (B * V₁ * B⁻¹ - dB t * B⁻¹) := by
    have h1 : ω₂ = R * ω₁ * R⁻¹ - dR * R⁻¹ := by
      have hmul := congrArg (fun M => M * R⁻¹) hω_rel
      rw [Matrix.add_mul, Matrix.mul_assoc, hRRinv, Matrix.mul_one] at hmul
      exact eq_sub_of_add_eq hmul
    rw [h1, hRω1Rinv, hdRRinv]
    ext i j; (by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
      simp [SpinConnectionAlgebra.tensorSum, h1, h2]); ring
  have hTrConj : ∀ (M U : Matrix (Fin 2) (Fin 2) ℂ), M.det = 1 →
      SpinConnectionAlgebra.TraceFree U → SpinConnectionAlgebra.TraceFree (M * U * M⁻¹) := by
    intro M U hMd hU
    have h1 : (M * U * M⁻¹).trace = U.trace := by
      rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ (by rw [hMd]; exact isUnit_one), Matrix.one_mul]
    simpa [SpinConnectionAlgebra.TraceFree, Matrix.trace] using h1.trans hU
  have hTrSub : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℂ),
      SpinConnectionAlgebra.TraceFree X → SpinConnectionAlgebra.TraceFree Y →
      SpinConnectionAlgebra.TraceFree (X - Y) := by
    intro X Y hX hY
    change (∑ a : Fin 2, (X a a - Y a a)) = 0
    rw [Finset.sum_sub_distrib, hX, hY, sub_zero]
  have hUV2 := SpinConnectionAlgebra.decomposition_unique ω₂
    (A * U₁ * A⁻¹ - dA t * A⁻¹) (B * V₁ * B⁻¹ - dB t * B⁻¹)
    (hTrSub _ _ (hTrConj A U₁ S.1.det_coe hω₁_sk.2.1) hTrA)
    (hTrSub _ _ (hTrConj B V₁ S.2.det_coe hω₁_sk.2.2.1) hTrB) hω₂_eq
  have hθ_rel : A * i3SolderMat ((F₁ y)⁻¹.mulVec v) * B.transpose =
      i3SolderMat ((F₂ (Φ y))⁻¹.mulVec (J.mulVec v)) := by
    have h1 : FullSpinGroup.vectorAction S ((F₁ y)⁻¹.mulVec v) = (F₂ (Φ y))⁻¹.mulVec (J.mulVec v) := by
      change (FullSpinGroup.vectorMatrix S).mulVec ((F₁ y)⁻¹.mulVec v) = _
      rw [hVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hF1_mul, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    rw [← h1]
    exact (j6_i3a_solder hi3a S ((F₁ y)⁻¹.mulVec v)).symm
  have hConjLT : L t * j6EinsteinLTConn Λ g₁ F₁ y v * (L t)⁻¹ =
      i3FullLTConn (Λ / 6) (A * U₁ * A⁻¹) (B * V₁ * B⁻¹) (i3SolderMat ((F₂ (Φ y))⁻¹.mulVec (J.mulVec v))) := by
    have hLinv_spin : (L t)⁻¹ = i3FullSpinMatrix S⁻¹ := by
      apply Matrix.inv_eq_right_inv; exact (j6_i3a_inv_det hi3a S).1
    rw [hLinv_spin]
    unfold j6EinsteinLTConn i3FullLTConn
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : i3FullSpinMatrix S * i3DiagSpinConn U₁ V₁ * i3FullSpinMatrix S⁻¹ =
        i3DiagSpinConn (A * U₁ * A⁻¹) (B * V₁ * B⁻¹) := by
      unfold i3FullSpinMatrix i3DiagSpinConn
      rw [j6_block4_diag_mul, j6_block4_diag_mul]
      have hS1i : (S⁻¹).1 = S.1⁻¹ := rfl
      have hS2i : ((S⁻¹).2)⁻¹ = S.2 := inv_inv S.2
      rw [hS1i, hS2i, hAinv_eq, hBinv_eq]
      congr 1
      rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 : i3FullSpinMatrix S * i3SpinConnBlock (Λ / 6) (i3SolderMat ((F₁ y)⁻¹.mulVec v)) * i3FullSpinMatrix S⁻¹ =
        i3SpinConnBlock (Λ / 6) (i3SolderMat ((F₂ (Φ y))⁻¹.mulVec (J.mulVec v))) := by
      rw [j6_i3a_conn hi3a S (Λ / 6) (i3SolderMat ((F₁ y)⁻¹.mulVec v)), hθ_rel]
    exact congrArg₂ HAdd.hAdd h1 h2
  rw [← j6_einsteinLTConn_smul, ← hJv_eq, ← hPush]
  change L t * j6EinsteinLTConn Λ g₁ F₁ y v * (L t)⁻¹ - dL t * (L t)⁻¹ =
    j6EinsteinLTConn Λ g₂ F₂ (Φ y) (J.mulVec v)
  rw [hConjLT, hdLL]
  change (i3Block4 (A * U₁ * A⁻¹) 0 0 (-(B * V₁ * B⁻¹).transpose) +
      i3Block4 0 ((algebraMap ℂ ℂ Complex.I) • i3SolderMat ((F₂ (Φ y))⁻¹.mulVec (J.mulVec v)))
        (((algebraMap ℂ ℂ Complex.I) * (Λ / 6)) • i3Adjugate2 (i3SolderMat ((F₂ (Φ y))⁻¹.mulVec (J.mulVec v)))) 0) -
    i3Block4 (dA t * A⁻¹) 0 0 (-(dB t * B⁻¹).transpose) =
    i3Block4 (SpinConnectionAlgebra.alpha ω₂) 0 0 (-(SpinConnectionAlgebra.beta ω₂).transpose) +
      i3Block4 0 ((algebraMap ℂ ℂ Complex.I) • i3SolderMat ((F₂ (Φ y))⁻¹.mulVec (J.mulVec v)))
        (((algebraMap ℂ ℂ Complex.I) * (Λ / 6)) • i3Adjugate2 (i3SolderMat ((F₂ (Φ y))⁻¹.mulVec (J.mulVec v)))) 0
  rw [← hUV2.1, ← hUV2.2]
  exact j6_block4_add_sub_diag _ _ _ _ _ _


private theorem j6_isometry_frameConn_gauge
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    {Λ : ℂ} {g₁ g₂ : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ}
    {Φ : Point → Point} {S_Φ : Point → FullSpinGroup.Spin}
    {γ₁ γ₂ : Point → Point → ℂ → Point}
    {P_LT₁ P_LT₂ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {R₁ R₂ T₁ T₂ : ℝ} {y₁ k₁ k₂ : Point} {lam : ℂ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hg₁_reg : ∀ z : Point, ‖z‖ < R₁ →
      (∀ a b, AnalyticAt ℂ (fun x => g₁ x a b) z) ∧
      (∀ a b, g₁ z a b = g₁ z b a) ∧ (g₁ z).det ≠ 0)
    (hg₂_reg : ∀ z : Point, ‖z‖ < R₂ →
      (∀ a b, AnalyticAt ℂ (fun x => g₂ x a b) z) ∧
      (∀ a b, g₂ z a b = g₂ z b a) ∧ (g₂ z).det ≠ 0)
    (hRad₁ : IsRadialFrameOn g₁ R₁ F₁) (hRad₂ : IsRadialFrameOn g₂ R₂ F₂)
    (hγ₁_diff : DifferentiableOn ℂ (γ₁ y₁ k₁) (Metric.ball (0 : ℂ) T₁))
    (hγ₂_diff : DifferentiableOn ℂ (γ₂ (Φ y₁) k₂) (Metric.ball (0 : ℂ) T₂))
    (hγ₁0 : γ₁ y₁ k₁ 0 = y₁)
    (hS_diff : ∀ t ∈ Metric.ball (0 : ℂ) T₁,
      ‖γ₁ y₁ k₁ t‖ < R₁ ∧ ‖Φ (γ₁ y₁ k₁ t)‖ < R₂ ∧ ‖lam * t‖ < T₂ ∧
      Φ (γ₁ y₁ k₁ t) = γ₂ (Φ y₁) k₂ (lam * t) ∧
      AnalyticAt ℂ Φ (γ₁ y₁ k₁ t) ∧
      ActualNonlinearMetricPullback.pullback Φ g₂ =ᶠ[𝓝 (γ₁ y₁ k₁ t)] g₁ ∧
      (∀ a b : Fin 2, AnalyticAt ℂ (fun z => (S_Φ z).1.val a b) (γ₁ y₁ k₁ t) ∧
        AnalyticAt ℂ (fun z => (S_Φ z).2.val a b) (γ₁ y₁ k₁ t)) ∧
      FullSpinGroup.vectorMatrix (S_Φ (γ₁ y₁ k₁ t)) =
        (F₂ (Φ (γ₁ y₁ k₁ t)))⁻¹ * ActualNonlinearMetricPullback.jacobian Φ (γ₁ y₁ k₁ t) * F₁ (γ₁ y₁ k₁ t))
    (hODE₁ : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₁)
      (fun t => j6EinsteinLTConn Λ g₁ F₁ (γ₁ y₁ k₁ t) (deriv (γ₁ y₁ k₁) t)) (fun t => P_LT₁ y₁ k₁ t))
    (hODE₂ : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂)
      (fun t => j6EinsteinLTConn Λ g₂ F₂ (γ₂ (Φ y₁) k₂ t) (deriv (γ₂ (Φ y₁) k₂) t)) (fun t => P_LT₂ (Φ y₁) k₂ t))
    (hTr₂ : ∀ s ∈ Metric.ball (0 : ℂ) T₂,
      (j6EinsteinLTConn Λ g₂ F₂ (γ₂ (Φ y₁) k₂ s) (deriv (γ₂ (Φ y₁) k₂) s)).trace = 0) :
    ∀ t : ℂ, ‖t‖ < T₁ →
      i3FullSpinMatrix (S_Φ (γ₁ y₁ k₁ t)) * P_LT₁ y₁ k₁ t =
        P_LT₂ (Φ y₁) k₂ (lam * t) * i3FullSpinMatrix (S_Φ y₁) := by
  let L : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t => i3FullSpinMatrix (S_Φ (γ₁ y₁ k₁ t))
  let dL : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun t i j => deriv (fun s => L s i j) t
  have hLdet : ∀ t ∈ Metric.ball (0 : ℂ) T₁, (L t).det = 1 :=
    fun t _ => (j6_i3a_inv_det hi3a (S_Φ (γ₁ y₁ k₁ t))).2.2
  have hGauge : ∀ t ∈ Metric.ball (0 : ℂ) T₁,
      j6MovingGaugeConn L dL (fun s => j6EinsteinLTConn Λ g₁ F₁ (γ₁ y₁ k₁ s) (deriv (γ₁ y₁ k₁) s)) t =
        lam • j6EinsteinLTConn Λ g₂ F₂ (γ₂ (Φ y₁) k₂ (lam * t)) (deriv (γ₂ (Φ y₁) k₂) (lam * t)) :=
    j6_isometry_moving_gauge_eq (Λ := Λ) hj6a hi3a hg₁_reg hg₂_reg hRad₁ hRad₂ hγ₁_diff hγ₂_diff hS_diff
  have hMov := j6_part3b_moving.1 (Metric.ball (0 : ℂ) T₁) L dL
    (fun s => j6EinsteinLTConn Λ g₁ F₁ (γ₁ y₁ k₁ s) (deriv (γ₁ y₁ k₁) s))
    (fun s => P_LT₁ y₁ k₁ s) hODE₁ hLdet
    (fun t ht => (j6_isometry_spin_deriv_data hi3a hγ₁_diff (fun s hs => (hS_diff s hs).2.2.2.2.2.2.1) t ht).2.1)
  have hG2_ode : J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₁)
      (fun t => lam • j6EinsteinLTConn Λ g₂ F₂ (γ₂ (Φ y₁) k₂ (lam * t)) (deriv (γ₂ (Φ y₁) k₂) (lam * t)))
      (fun t => L t * P_LT₁ y₁ k₁ t * (L 0)⁻¹) := by
    refine ⟨hMov.1.1, hMov.1.2.1, fun t ht i j => ?_⟩
    simpa [hGauge t ht] using hMov.1.2.2 t ht i j
  have hRep := hj2.1.2.2.1 (Metric.ball (0 : ℂ) T₂) (Metric.ball (0 : ℂ) T₁)
    (fun s => j6EinsteinLTConn Λ g₂ F₂ (γ₂ (Φ y₁) k₂ s) (deriv (γ₂ (Φ y₁) k₂) s))
    (fun t => lam • j6EinsteinLTConn Λ g₂ F₂ (γ₂ (Φ y₁) k₂ (lam * t)) (deriv (γ₂ (Φ y₁) k₂) (lam * t)))
    (fun s => P_LT₂ (Φ y₁) k₂ s) 0 lam
    (convex_ball 0 T₂) Metric.isOpen_ball (convex_ball 0 T₁)
    (by simpa using hT₁) (by simpa using hT₂)
    (fun t ht => by simpa only [Metric.mem_ball, dist_zero_right, zero_add] using (hS_diff t ht).2.2.1)
    hODE₂ hTr₂ (fun t _ => by simp)
  intro t ht
  have htB : t ∈ Metric.ball (0 : ℂ) T₁ := by simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hEq := (hRep.2.2 (fun s => L s * P_LT₁ y₁ k₁ s * (L 0)⁻¹) hG2_ode t htB).2
  have hP20 : P_LT₂ (Φ y₁) k₂ 0 = 1 := hODE₂.2.1
  rw [zero_add, hP20, Matrix.mul_one] at hEq
  have hL0u : IsUnit (L 0).det := by rw [hLdet 0 (by simpa using hT₁)]; exact isUnit_one
  have hL0_eq : L 0 = i3FullSpinMatrix (S_Φ y₁) := by simp [L, hγ₁0]
  calc i3FullSpinMatrix (S_Φ (γ₁ y₁ k₁ t)) * P_LT₁ y₁ k₁ t
      = (L t * P_LT₁ y₁ k₁ t * (L 0)⁻¹) * L 0 := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL0u, Matrix.mul_one]
    _ = P_LT₂ (Φ y₁) k₂ (lam * t) * i3FullSpinMatrix (S_Φ y₁) := by rw [hEq, hL0_eq]

private theorem j6_frame_close_mulVec_bound {F : Matrix Index Index ℂ}
    (hF : ∀ a b : Index, ‖F a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100) (v : Point) :
    ‖F.mulVec v - v‖ ≤ (1 / 25 : ℝ) * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro a
  have hdiff : (F.mulVec v - v) a = ∑ b : Index, (F a b - (1 : Matrix Index Index ℂ) a b) * v b := by
    simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  rw [hdiff]
  calc ‖∑ b : Index, (F a b - (1 : Matrix Index Index ℂ) a b) * v b‖
      ≤ ∑ b : Index, ‖(F a b - (1 : Matrix Index Index ℂ) a b) * v b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Index, (1 / 100 : ℝ) * ‖v‖ := Finset.sum_le_sum fun b _ => by
        rw [norm_mul]; exact mul_le_mul (hF a b) (norm_le_pi_norm v b) (norm_nonneg _) (by norm_num)
    _ = (1 / 25 : ℝ) * ‖v‖ := by
        simp [Finset.sum_const, Fintype.card_prod]; ring

private theorem j6_nullDir_norm_bounds (c : Bool × Bool) (z : ℂ × ℂ) {B : ℝ}
    (hB : 1 ≤ B) (hz1 : ‖z.1‖ ≤ B) (hz2 : ‖z.2‖ ≤ B) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 ∧ ‖nullDir c z‖ ≤ B * B := by
  refine ⟨by simp [nullDir, p1Spinor], ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro p
  have h1 : ‖p1Spinor c.1 z.1 p.1‖ ≤ B := by
    unfold p1Spinor; split_ifs
    · simpa using hB
    · exact hz1
  have h2 : ‖p1Spinor c.2 z.2 p.2‖ ≤ B := by
    unfold p1Spinor; split_ifs
    · simpa using hB
    · exact hz2
  simpa [nullDir, norm_mul] using mul_le_mul h1 h2 (norm_nonneg _) (by linarith only [hB])


private theorem j6_target_curved_data
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (h42hit : T_4_2_hit_atlas)
    {Λ : ℂ} {κ' : Type} {S₂ : RayTuple κ'} {g₂ hN₂ : MetricField} {ρ₂ : ℝ}
    {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hEin₂ : IsMarkedEinsteinGerm Λ g₂)
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) :
    ∃ w : ((Point → Matrix Index Index ℂ) × (Point → Point → ℂ → Point) ×
           (ℝ × ℝ × ℝ × ℝ × ℝ) × (Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)) ×
          ((Index → Point → Point → ℂ) × (Bool × Bool → Point → ℂ × ℂ → (Fin 5 → ℂ)) ×
           (Bool × Bool → Point → ℂ × ℂ → ℂ) × (Bool × Bool → Point → ℂ × ℂ → ℂ)) ×
          ((Point → FullSpinGroup.Spin) × ℝ × ℝ),
      let F₂ := w.1.1
      let γ₂ := w.1.2.1
      let R₂ := w.1.2.2.1.1
      let r₂ := w.1.2.2.1.2.1
      let K₂ := w.1.2.2.1.2.2.1
      let T₂_h := w.1.2.2.1.2.2.2.1
      let T₂ := w.1.2.2.1.2.2.2.2
      let P_LT₂ := w.1.2.2.2
      let τ₂_hit := w.2.1.1
      let hw₂ := w.2.1.2.1
      let hs₂ := w.2.1.2.2.1
      let hτ₂ := w.2.1.2.2.2
      let S_Q₂ := w.2.2.1
      let r_Q := w.2.2.2.1
      let ρ_hit2 := w.2.2.2.2
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ₂_hit := hitTransition F₂ γ₂ T₂ r₂ e
      let U₂ := fun i => canonChart r₂ (e i)
      let O_hit₂ := fun i j => hitOverlap F₂ γ₂ T₂ r₂ (e i) (e j)
      let T_LT₂ := j2RayLTTransition (fun _ => 1) F₂ γ₂ P_LT₂ T₂ e φ₂_hit
      0 < r₂ ∧ r₂ ≤ R₂ ∧ 0 < T₂ ∧ T₂ ≤ T₂_h ∧ 0 < ρ_hit2 ∧
      IsHitFlowData g₂ F₂ γ₂ R₂ r₂ K₂ T₂ ∧
      IsRadialFrameOn g₂ R₂ F₂ ∧
      IsHitTransition F₂ γ₂ T₂ r₂ e φ₂_hit ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT₂ q.1 q.2.1 q.2.2 a b)
        (flowDom r₂ K₂ T₂)) ∧
      (∀ x k : Point, ‖x‖ < r₂ → ‖k‖ < K₂ →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂)
          (fun t => j6EinsteinLTConn Λ g₂ F₂ (γ₂ x k t) (deriv (γ₂ x k) t)) (fun t => P_LT₂ x k t) ∧
        ∀ t : ℂ, ‖t‖ < T₂ →
          j3PullbackTwoForm (P_LT₂ x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (P_LT₂ x k t) (i3InfinityContra (Λ / 6)) =
            i3InfinityContra (Λ / 6)) ∧
      (∀ (x k : Point) (τ a : ℂ), ‖x‖ < r₂ → ‖k‖ < K₂ → ‖τ‖ < T₂ →
        ‖γ₂ x k τ‖ < r₂ → ‖a • deriv (γ₂ x k) τ‖ < K₂ →
        (P_LT₂ x k τ).det = 1 ∧
        ∀ s : ℂ, ‖s‖ < T₂ → ‖τ + a * s‖ < T₂ →
          P_LT₂ (γ₂ x k τ) (a • deriv (γ₂ x k) τ) s * P_LT₂ x k τ = P_LT₂ x k (τ + a * s)) ∧
      J2IsDescendedLTBundleCocycle U₂ O_hit₂ φ₂_hit T_LT₂ ∧
      (∀ p : Index, ∀ x k : Point, ‖x‖ < R₂ → ‖k‖ < K₂ → 1 / 50 < ‖k p‖ →
        (∀ t t' : ℂ, ‖t‖ < T₂_h → ‖t'‖ < T₂_h → γ₂ x k t p = γ₂ x k t' p → t = t') ∧
        (2 * ‖x p‖ < ‖k p‖ * T₂_h →
          ‖τ₂_hit p x k‖ ≤ 2 * ‖x p‖ / ‖k p‖ ∧ γ₂ x k (τ₂_hit p x k) p = 0)) ∧
      (∀ c : Bool × Bool, DifferentiableOn ℂ
        (fun q : Point × (ℂ × ℂ) => (hw₂ c q.1 q.2, hs₂ c q.1 q.2, hτ₂ c q.1 q.2))
        {q | ‖q.1‖ < R₂ / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4}) ∧
      (∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ),
        ‖x‖ < r₂ / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        hw₂ c x z ∈ canonChart r₂ c ∧ hs₂ c x z ≠ 0 ∧
        canonHitAt F₂ γ₂ T₂ x ((F₂ x).mulVec (nullDir c z)) c (hw₂ c x z) (hs₂ c x z) (hτ₂ c x z)) ∧
      0 < r_Q ∧ r_Q ≤ r₂ / 5 ∧ S_Q₂ 0 = 1 ∧
      (∀ a b : Fin 2,
        DifferentiableOn ℂ (fun y => (S_Q₂ y).1.val a b) (Metric.ball (0 : Point) r_Q) ∧
        DifferentiableOn ℂ (fun y => (S_Q₂ y).2.val a b) (Metric.ball (0 : Point) r_Q)) ∧
      (∀ y : Point, ‖y‖ < r_Q →
        φ₂ (ψ₂ y) = y ∧
        FullSpinGroup.vectorMatrix (S_Q₂ y) =
          (F₂ y)⁻¹ * (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y))) ∧
      (∀ u ∈ Metric.ball (0 : Point) ρ_hit2,
        ‖φ₂ u‖ < min r_Q (T₂ / 500)) := by
  rcases h42hit Λ g₂ hEin₂ with ⟨F₂, γ₂, ρ₂_h, R₂, K₂, T₂_h, h42⟩
  have hR₂_pos := h42.1
  have h3R₂T₂ := h42.2.1
  have hR₂ρ := h42.2.2.1
  have hK₂_pos := h42.2.2.2.1
  have hg₂_reg := h42.2.2.2.2.1
  have hFam₂ := h42.2.2.2.2.2.1
  have hγ₂_an := h42.2.2.2.2.2.2.1
  have hF₂_close := h42.2.2.2.2.2.2.2.1
  have hγ₂_vel := h42.2.2.2.2.2.2.2.2.1
  rcases h42.2.2.2.2.2.2.2.2.2.1 with ⟨τ₂_hit, hτ₂_prop⟩
  rcases h42.2.2.2.2.2.2.2.2.2.2.1 with ⟨hw₂, hs₂, hτ₂, hwhp⟩
  have hwh_diff := hwhp.1
  have hwh_hits := hwhp.2
  have hHit₂_full := h42.2.2.2.2.2.2.2.2.2.2.2.1
  have hTrans₂ := h42.2.2.2.2.2.2.2.2.2.2.2.2
  have hT₂_h_pos : 0 < T₂_h := by linarith only [hR₂_pos, h3R₂T₂]
  rcases hj6a.2.2.1 Λ g₂ hEin₂ F₂ γ₂ ρ₂_h R₂ K₂ T₂_h R₂ T₂_h hR₂_pos h3R₂T₂ hR₂ρ hK₂_pos hR₂_pos hT₂_h_pos
      hg₂_reg hFam₂ hγ₂_an hF₂_close hγ₂_vel hHit₂_full hTrans₂ with ⟨r₂, T₂, P_LT₂, hCocP⟩
  have hr₂_le := hCocP.1
  have hT₂_le := hCocP.2.1
  have hHit₂ := hCocP.2.2.1
  have hRad₂ := hCocP.2.2.2.1
  have hTrans₂_loc := hCocP.2.2.2.2.1
  have hP₂_diff := hCocP.2.2.2.2.2.1
  have hP₂_ode := hCocP.2.2.2.2.2.2.1
  have hRep₂ := hCocP.2.2.2.2.2.2.2.1
  have hCoc₂ := hCocP.2.2.2.2.2.2.2.2
  have hr₂_pos : 0 < r₂ := hHit₂.1
  have hr₂_le_R₂ : r₂ ≤ R₂ := hr₂_le.trans (min_le_left _ _)
  have hT₂_le_T₂h : T₂ ≤ T₂_h := hT₂_le.trans (min_le_left _ _)
  have h3r₂T₂ : 3 * r₂ ≤ T₂ := hHit₂.2.1
  have hT₂_pos : 0 < T₂ := by linarith only [hr₂_pos, h3r₂T₂]
  -- Build S_Q₂ near 0 lifting R₂_mat(x) := (F₂ x)⁻¹ * (jacobian φ₂ (ψ₂ x) * E₂ (ψ₂ x))
  have hA1 := hAdm.1
  have hNorm₂ := hA1.1
  have hE₂_rad := hA1.2.1
  have hφ₂_an0 := hA1.2.2.1
  have hφ₂_0 := hA1.2.2.2.1
  have hφ₂_d0 := hA1.2.2.2.2.1
  have hψ₂_an0 := hA1.2.2.2.2.2.1
  have hψ₂_0 := hA1.2.2.2.2.2.2.1
  have hφψ_ev := hA1.2.2.2.2.2.2.2.2.2.1
  have hChart₂ := hA1.2.2.2.2.2.2.2.2.2.2
  have hρ₂_pos : 0 < ρ₂ := hNorm₂.1
  have hψ₂_pre : ψ₂ ⁻¹' Metric.ball (0 : Point) ρ₂ ∈ 𝓝 (0 : Point) :=
    hψ₂_an0.continuousAt.preimage_mem_nhds (by rw [hψ₂_0]; exact Metric.isOpen_ball.mem_nhds (by simpa using hρ₂_pos))
  have hR₂_nhds : Metric.ball (0 : Point) R₂ ∈ 𝓝 (0 : Point) := Metric.isOpen_ball.mem_nhds (by simpa using hR₂_pos)
  have hψ₂_ev_an : ∀ᶠ x in 𝓝 (0 : Point), AnalyticAt ℂ ψ₂ x := hψ₂_an0.eventually_analyticAt
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hψ₂_pre (Filter.inter_mem hR₂_nhds
      (Filter.inter_mem hφψ_ev hψ₂_ev_an))) with
    ⟨ρ_R2, hρR2_pos, hρR2_sub⟩
  let R₂_mat : Point → Matrix Index Index ℂ := fun x =>
    (F₂ x)⁻¹ * (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ x) * E₂ (ψ₂ x))
  have hR₂_an : ∀ x ∈ Metric.ball (0 : Point) ρ_R2, ∀ a b : Index, AnalyticAt ℂ (fun z => R₂_mat z a b) x := by
    intro x hx a b
    rcases hρR2_sub hx with ⟨hψx_ball, hx_R2, _, hψx_an⟩
    have hF₂_an : ∀ p q, AnalyticAt ℂ (fun z => F₂ z p q) x := (hRad₂.2 x hx_R2).1
    have hF₂_det : (F₂ x).det ≠ 0 := j6_frame_det_ne_zero (hRad₂.2 x hx_R2).2.1
    have hF₂inv_an := j6_analyticAt_inv hF₂_an hF₂_det
    have hφ_at := (hChart₂ (ψ₂ x) hψx_ball).1
    have hE_at : ∀ p q, AnalyticAt ℂ (fun u => E₂ u p q) (ψ₂ x) := (hE₂_rad.2 (ψ₂ x) hψx_ball).1
    have hEq : (fun z => R₂_mat z a b) = fun z =>
        ∑ c : Index, (F₂ z)⁻¹ a c *
          ∑ d : Index, ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ z) c d * E₂ (ψ₂ z) d b := by
      funext z; simp only [R₂_mat, Matrix.mul_apply]
    rw [hEq]
    exact Finset.analyticAt_fun_sum Finset.univ fun c _ => (hF₂inv_an a c).mul
      (Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        ((j6_jacobian_analyticAt hφ_at c d).comp hψx_an).mul ((hE_at d b).comp hψx_an))
  have hR₂_0 : R₂_mat 0 = 1 := by
    have hJ0 : ActualNonlinearMetricPullback.jacobian φ₂ 0 = 1 := by
      ext a b
      rw [ActualNonlinearMetricPullback.jacobian_apply, hφ₂_d0.fderiv]
      simp [Matrix.one_apply, Pi.single_apply]
    simp [R₂_mat, hRad₂.1, hψ₂_0, hJ0, hE₂_rad.1]
  have hR₂_orth : ∀ x ∈ Metric.ball (0 : Point) ρ_R2,
      (R₂_mat x).transpose * FixedTangent.metric * R₂_mat x = FixedTangent.metric := by
    intro x hx
    rcases hρR2_sub hx with ⟨hψx_ball, hx_R2, hφψx, _⟩
    have hF₂_gram : (F₂ x).transpose * g₂ x * F₂ x = FixedTangent.metric := (hRad₂.2 x hx_R2).2.1
    have hF₂_det : (F₂ x).det ≠ 0 := j6_frame_det_ne_zero hF₂_gram
    have hF₂_inv : (F₂ x)⁻¹ * F₂ x = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF₂_det)
    have hF₂_invR : F₂ x * (F₂ x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF₂_det)
    have hF₂_tinv : ((F₂ x)⁻¹).transpose * (F₂ x).transpose = 1 := by
      rw [← Matrix.transpose_mul, hF₂_invR, Matrix.transpose_one]
    have hg₂_eq : g₂ x = ((F₂ x)⁻¹).transpose * FixedTangent.metric * (F₂ x)⁻¹ := by
      calc g₂ x = 1 * g₂ x * 1 := by simp
        _ = (((F₂ x)⁻¹).transpose * (F₂ x).transpose) * g₂ x * (F₂ x * (F₂ x)⁻¹) := by
            rw [hF₂_tinv, hF₂_invR]
        _ = ((F₂ x)⁻¹).transpose * ((F₂ x).transpose * g₂ x * F₂ x) * (F₂ x)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = ((F₂ x)⁻¹).transpose * FixedTangent.metric * (F₂ x)⁻¹ := by rw [hF₂_gram]
    have hpb_x : (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ x)).transpose * g₂ x *
        ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ x) = hN₂ (ψ₂ x) := by
      have h1 := (hChart₂ (ψ₂ x) hψx_ball).2.2.2.1.self_of_nhds
      have hx' : φ₂ (ψ₂ x) = x := hφψx
      change (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ x)).transpose * g₂ (φ₂ (ψ₂ x)) *
          ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ x) = hN₂ (ψ₂ x) at h1
      rw [hx'] at h1
      exact h1
    have hE₂_gram : (E₂ (ψ₂ x)).transpose * hN₂ (ψ₂ x) * E₂ (ψ₂ x) = FixedTangent.metric :=
      (hE₂_rad.2 (ψ₂ x) hψx_ball).2.1
    calc (R₂_mat x).transpose * FixedTangent.metric * R₂_mat x
        = (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ x) * E₂ (ψ₂ x)).transpose *
            (((F₂ x)⁻¹).transpose * FixedTangent.metric * (F₂ x)⁻¹) *
            (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ x) * E₂ (ψ₂ x)) := by
          simp only [R₂_mat, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (E₂ (ψ₂ x)).transpose *
            ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ x)).transpose * g₂ x *
              ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ x)) * E₂ (ψ₂ x) := by
          rw [← hg₂_eq]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = FixedTangent.metric := by rw [hpb_x, hE₂_gram]
  rcases j6_spin_lift_near_one hj2 hρR2_pos hR₂_an hR₂_0 hR₂_orth with ⟨ρ_sq2, S_Q₂, hSQp⟩
  have hρsq2_pos := hSQp.1
  have hρsq2_le := hSQp.2.1
  have hSQ2_0 := hSQp.2.2.1
  have hSQ2_prop := hSQp.2.2.2
  let r_Q : ℝ := min (r₂ / 5) ρ_sq2
  have hrQ_pos : 0 < r_Q := lt_min (by linarith only [hr₂_pos]) hρsq2_pos
  have hrQ_le_r25 : r_Q ≤ r₂ / 5 := min_le_left _ _
  have hrQ_le_sq2 : r_Q ≤ ρ_sq2 := min_le_right _ _
  have hrQ_le_R2 : r_Q ≤ ρ_R2 := hrQ_le_sq2.trans hρsq2_le
  have hSQ2_diff : ∀ a b : Fin 2,
      DifferentiableOn ℂ (fun y => (S_Q₂ y).1.val a b) (Metric.ball (0 : Point) r_Q) ∧
      DifferentiableOn ℂ (fun y => (S_Q₂ y).2.val a b) (Metric.ball (0 : Point) r_Q) := fun a b =>
    ⟨fun y hy => ((hSQ2_prop y (Metric.ball_subset_ball hrQ_le_sq2 hy)).2 a b).1.differentiableAt.differentiableWithinAt,
     fun y hy => ((hSQ2_prop y (Metric.ball_subset_ball hrQ_le_sq2 hy)).2 a b).2.differentiableAt.differentiableWithinAt⟩
  have hSQ2_all : ∀ y : Point, ‖y‖ < r_Q →
      φ₂ (ψ₂ y) = y ∧
      FullSpinGroup.vectorMatrix (S_Q₂ y) =
        (F₂ y)⁻¹ * (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y)) := by
    intro y hy
    have hyB : y ∈ Metric.ball (0 : Point) r_Q := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    exact ⟨(hρR2_sub (Metric.ball_subset_ball hrQ_le_R2 hyB)).2.2.1,
      (hSQ2_prop y (Metric.ball_subset_ball hrQ_le_sq2 hyB)).1⟩
  let r_tgt : ℝ := min r_Q (T₂ / 500)
  have hr_tgt_pos : 0 < r_tgt := lt_min hrQ_pos (by linarith only [hT₂_pos])
  have hφ₂_pre : φ₂ ⁻¹' Metric.ball (0 : Point) r_tgt ∈ 𝓝 (0 : Point) :=
    hφ₂_an0.continuousAt.preimage_mem_nhds (by rw [hφ₂_0]; exact Metric.isOpen_ball.mem_nhds (by simpa using hr_tgt_pos))
  rcases Metric.mem_nhds_iff.mp hφ₂_pre with ⟨ρ_hit2, hρhit2_pos, hρhit2_sub⟩
  refine ⟨((F₂, γ₂, (R₂, r₂, K₂, T₂_h, T₂), P_LT₂), (τ₂_hit, hw₂, hs₂, hτ₂), (S_Q₂, r_Q, ρ_hit2)),
    hr₂_pos, hr₂_le_R₂, hT₂_pos, hT₂_le_T₂h, hρhit2_pos,
    hHit₂, hRad₂, hTrans₂_loc, hP₂_diff, hP₂_ode, hRep₂, hCoc₂,
    fun p x k hx hk hkp => (hτ₂_prop p).2 x k hx hk hkp, hwh_diff,
    fun x c z hx hz1 hz2 => hwh_hits r₂ T₂ hr₂_pos hr₂_le_R₂ h3r₂T₂ hT₂_le_T₂h x c z hx hz1 hz2,
    hrQ_pos, hrQ_le_r25, hSQ2_0, hSQ2_diff, hSQ2_all, fun u hu => ?_⟩
  simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, r_tgt] using hρhit2_sub hu


private theorem j6_flow_differentiableAt_time {γ : Point → Point → ℂ → Point} {R K T : ℝ}
    (hγ : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T))
    {x k : Point} {s : ℂ} (hx : ‖x‖ < R) (hk : ‖k‖ < K) (hs : ‖s‖ < T) :
    DifferentiableAt ℂ (γ x k) s := by
  change DifferentiableAt ℂ ((fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) ∘ fun t : ℂ => (x, k, t)) s
  exact (hγ (x, k, s) ⟨hx, hk, hs⟩).differentiableAt.comp s
    ((differentiableAt_const x).prodMk ((differentiableAt_const k).prodMk differentiableAt_id))

private theorem j6_curved_nat_spin_lift
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    {g₁ g₂ : MetricField} {ρ' : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ Φ : Point → Point}
    {s_spin : FullSpinGroup.Spin}
    {F₁ F₂ : Point → Matrix Index Index ℂ} {R₁ R₂ r₂ T₂ r_Q : ℝ}
    {S_Q₂ : Point → FullSpinGroup.Spin}
    (hIso : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ Φ s_spin)
    (hR₁_pos : 0 < R₁) (hr₂_pos : 0 < r₂) (hr₂_le_R₂ : r₂ ≤ R₂) (hrQ_le : r_Q ≤ r₂ / 5)
    (hRad₁_R₁ : IsRadialFrameOn g₁ R₁ F₁) (hRad₂ : IsRadialFrameOn g₂ R₂ F₂)
    (hSQ2_vec : ∀ y : Point, ‖y‖ < r_Q →
      FullSpinGroup.vectorMatrix (S_Q₂ y) =
        (F₂ y)⁻¹ * (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y)))
    (hΦ0_bd : ‖Φ 0‖ < min r_Q (T₂ / 500)) :
    ∃ (r_bd M_S : ℝ) (S_Φ : Point → FullSpinGroup.Spin),
      0 < r_bd ∧ 0 < M_S ∧ S_Φ 0 = S_Q₂ (Φ 0) * s_spin ∧
      (∀ y : Point, ‖y‖ < r_bd →
        ‖y‖ < R₁ ∧ ‖Φ y‖ < r₂ / 5 ∧ ‖Φ y‖ < T₂ / 500 ∧ ‖Φ y‖ < R₂ ∧
        AnalyticAt ℂ Φ y ∧ ActualNonlinearMetricPullback.pullback Φ g₂ =ᶠ[𝓝 y] g₁ ∧
        FullSpinGroup.vectorMatrix (S_Φ y) =
          (F₂ (Φ y))⁻¹ * ActualNonlinearMetricPullback.jacobian Φ y * F₁ y ∧
        ∀ a b : Fin 2,
          AnalyticAt ℂ (fun z => (S_Φ z).1.val a b) y ∧
          AnalyticAt ℂ (fun z => (S_Φ z).2.val a b) y ∧
          ‖(S_Φ y).1.val a b‖ ≤ M_S ∧ ‖(S_Φ y).2.val a b‖ ≤ M_S) := by
  have hΦ0_rQ : ‖Φ 0‖ < r_Q := lt_of_lt_of_le hΦ0_bd (min_le_left _ _)
  let r_tgt : ℝ := min r_Q (T₂ / 500)
  have hΦ_an0 : AnalyticAt ℂ Φ 0 := hIso.1
  have hΦ_pre : Φ ⁻¹' Metric.ball (0 : Point) r_tgt ∈ 𝓝 (0 : Point) :=
    hΦ_an0.continuousAt.preimage_mem_nhds
      ((Metric.isOpen_ball (x := (0 : Point)) (ε := r_tgt)).mem_nhds
        (by simpa only [Metric.mem_ball, dist_zero_right, r_tgt] using hΦ0_bd))
  have hR₁_nhds : Metric.ball (0 : Point) R₁ ∈ 𝓝 (0 : Point) :=
    (Metric.isOpen_ball (x := (0 : Point)) (ε := R₁)).mem_nhds
      (by simpa only [Metric.mem_ball, dist_zero_right, norm_zero] using hR₁_pos)
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hΦ_pre (Filter.inter_mem hR₁_nhds
      (Filter.inter_mem hΦ_an0.eventually_analyticAt hIso.2.2.2.2.eventually_nhds))) with
    ⟨ρ_iso, hρiso_pos, hρiso_sub⟩
  let S₀ : FullSpinGroup.Spin := S_Q₂ (Φ 0) * s_spin
  let R_Φ : Point → Matrix Index Index ℂ := fun y =>
    (F₂ (Φ y))⁻¹ * ActualNonlinearMetricPullback.jacobian Φ y * F₁ y
  let R_base : Point → Matrix Index Index ℂ := fun y =>
    R_Φ y * FullSpinGroup.vectorMatrix S₀⁻¹
  have hJΦ0 : ActualNonlinearMetricPullback.jacobian Φ 0 =
      (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (Φ 0)) * E₂ (ψ₂ (Φ 0))) *
        FullSpinGroup.vectorMatrix s_spin := by
    ext a b
    rw [ActualNonlinearMetricPullback.jacobian_apply, hIso.2.2.2.1.fderiv, Matrix.mul_assoc]
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hRΦ0 : R_Φ 0 = FullSpinGroup.vectorMatrix S₀ := by
    change (F₂ (Φ 0))⁻¹ * ActualNonlinearMetricPullback.jacobian Φ 0 * F₁ 0 = _
    rw [hJΦ0, hRad₁_R₁.1, Matrix.mul_one, ← Matrix.mul_assoc, ← hSQ2_vec (Φ 0) hΦ0_rQ,
      ← FullSpinGroup.vectorMatrix_mul]
  have hRbase0 : R_base 0 = 1 := by
    simp [R_base, hRΦ0, ← FullSpinGroup.vectorMatrix_mul, FullSpinGroup.vectorMatrix_one]
  have hRbase_an : ∀ y ∈ Metric.ball (0 : Point) ρ_iso, ∀ a b : Index, AnalyticAt ℂ (fun z => R_base z a b) y := by
    intro y hy a b
    rcases hρiso_sub hy with ⟨hΦy_tgt, hy_R1, hΦy_an, _⟩
    have hΦy_R2 : Φ y ∈ Metric.ball (0 : Point) R₂ := by
      have h1 : ‖Φ y‖ < r₂ / 5 :=
        (lt_of_lt_of_le (by simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hΦy_tgt) (min_le_left _ _)).trans_le hrQ_le
      rw [Metric.mem_ball, dist_zero_right]; linarith only [h1, hr₂_pos, hr₂_le_R₂]
    have hF₂inv_an : ∀ p q, AnalyticAt ℂ (fun z => (F₂ (Φ z))⁻¹ p q) y :=
      j6_analyticAt_inv (fun p q => ((hRad₂.2 (Φ y) hΦy_R2).1 p q).comp hΦy_an)
        (j6_frame_det_ne_zero (hRad₂.2 (Φ y) hΦy_R2).2.1)
    have hRΦ_an : ∀ p q, AnalyticAt ℂ (fun z => R_Φ z p q) y := fun p q =>
      Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        (Finset.analyticAt_fun_sum Finset.univ fun d _ =>
          (hF₂inv_an p d).mul (j6_jacobian_analyticAt hΦy_an d c)).mul ((hRad₁_R₁.2 y hy_R1).1 c q)
    have hEq : (fun z => R_base z a b) = fun z => ∑ c : Index, R_Φ z a c * FullSpinGroup.vectorMatrix S₀⁻¹ c b := by
      funext z; simp only [R_base, Matrix.mul_apply]
    rw [hEq]
    exact Finset.analyticAt_fun_sum Finset.univ fun c _ =>
      (hRΦ_an a c).mul (show AnalyticAt ℂ (fun _ => FullSpinGroup.vectorMatrix S₀⁻¹ c b) y from analyticAt_const)
  have hRbase_orth : ∀ y ∈ Metric.ball (0 : Point) ρ_iso,
      (R_base y).transpose * FixedTangent.metric * R_base y = FixedTangent.metric := by
    intro y hy
    rcases hρiso_sub hy with ⟨hΦy_tgt, hy_R1, _, hpb_y⟩
    have hΦy_R2 : Φ y ∈ Metric.ball (0 : Point) R₂ := by
      have h1 : ‖Φ y‖ < r₂ / 5 :=
        (lt_of_lt_of_le (by simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hΦy_tgt) (min_le_left _ _)).trans_le hrQ_le
      rw [Metric.mem_ball, dist_zero_right]; linarith only [h1, hr₂_pos, hr₂_le_R₂]
    have hF₂_gram : (F₂ (Φ y)).transpose * g₂ (Φ y) * F₂ (Φ y) = FixedTangent.metric := (hRad₂.2 (Φ y) hΦy_R2).2.1
    have hF₂_det : (F₂ (Φ y)).det ≠ 0 := j6_frame_det_ne_zero hF₂_gram
    have hF₂_invR : F₂ (Φ y) * (F₂ (Φ y))⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF₂_det)
    have hF₂_tinv : ((F₂ (Φ y))⁻¹).transpose * (F₂ (Φ y)).transpose = 1 := by
      rw [← Matrix.transpose_mul, hF₂_invR, Matrix.transpose_one]
    have hg₂_eq : g₂ (Φ y) = ((F₂ (Φ y))⁻¹).transpose * FixedTangent.metric * (F₂ (Φ y))⁻¹ := by
      calc g₂ (Φ y) = (((F₂ (Φ y))⁻¹).transpose * (F₂ (Φ y)).transpose) * g₂ (Φ y) * (F₂ (Φ y) * (F₂ (Φ y))⁻¹) := by
            rw [hF₂_tinv, hF₂_invR, Matrix.one_mul, Matrix.mul_one]
        _ = ((F₂ (Φ y))⁻¹).transpose * ((F₂ (Φ y)).transpose * g₂ (Φ y) * F₂ (Φ y)) * (F₂ (Φ y))⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = ((F₂ (Φ y))⁻¹).transpose * FixedTangent.metric * (F₂ (Φ y))⁻¹ := by rw [hF₂_gram]
    have hRΦ_orth : (R_Φ y).transpose * FixedTangent.metric * R_Φ y = FixedTangent.metric := by
      have h1 : (ActualNonlinearMetricPullback.jacobian Φ y).transpose * g₂ (Φ y) *
          ActualNonlinearMetricPullback.jacobian Φ y = g₁ y := hpb_y.self_of_nhds
      calc (R_Φ y).transpose * FixedTangent.metric * R_Φ y
          = (F₁ y).transpose * ((ActualNonlinearMetricPullback.jacobian Φ y).transpose *
              (((F₂ (Φ y))⁻¹).transpose * FixedTangent.metric * (F₂ (Φ y))⁻¹) *
              ActualNonlinearMetricPullback.jacobian Φ y) * F₁ y := by
            simp only [R_Φ, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (F₁ y).transpose * g₁ y * F₁ y := by rw [← hg₂_eq, h1]
        _ = FixedTangent.metric := (hRad₁_R₁.2 y hy_R1).2.1
    have hS0_orth : (FullSpinGroup.vectorMatrix S₀⁻¹).transpose * FixedTangent.metric *
        FullSpinGroup.vectorMatrix S₀⁻¹ = FixedTangent.metric := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm, ← FullSpinGroup.metric_columns_preserved S₀⁻¹ a b]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    calc (R_base y).transpose * FixedTangent.metric * R_base y
        = (FullSpinGroup.vectorMatrix S₀⁻¹).transpose * ((R_Φ y).transpose * FixedTangent.metric * R_Φ y) *
            FullSpinGroup.vectorMatrix S₀⁻¹ := by
          simp only [R_base, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = FixedTangent.metric := by rw [hRΦ_orth, hS0_orth]
  rcases j6_spin_lift_near_one hj2 hρiso_pos hRbase_an hRbase0 hRbase_orth with
    ⟨r_lift, S_base, hrlift_pos, hrlift_le, hSbase0, hSbase_prop⟩
  let S_Φ : Point → FullSpinGroup.Spin := fun y => S_base y * S₀
  have hSΦ0 : S_Φ 0 = S_Q₂ (Φ 0) * s_spin := by simp [S_Φ, hSbase0, S₀]
  have hSΦ_vec : ∀ y ∈ Metric.ball (0 : Point) r_lift, FullSpinGroup.vectorMatrix (S_Φ y) = R_Φ y := by
    intro y hy
    change FullSpinGroup.vectorMatrix (S_base y * S₀) = R_Φ y
    rw [FullSpinGroup.vectorMatrix_mul, (hSbase_prop y hy).1]
    dsimp only [R_base]
    rw [Matrix.mul_assoc, ← FullSpinGroup.vectorMatrix_mul, inv_mul_cancel,
      FullSpinGroup.vectorMatrix_one, Matrix.mul_one]
  have hSΦ_an : ∀ y ∈ Metric.ball (0 : Point) r_lift, ∀ a b : Fin 2,
      AnalyticAt ℂ (fun z => (S_Φ z).1.val a b) y ∧ AnalyticAt ℂ (fun z => (S_Φ z).2.val a b) y := by
    intro y hy a b
    refine ⟨?_, ?_⟩
    · have hEq : (fun z => (S_Φ z).1.val a b) = fun z => ∑ c : Fin 2, (S_base z).1.val a c * S₀.1.val c b := by
        funext z; exact Matrix.mul_apply
      rw [hEq]
      exact Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        ((hSbase_prop y hy).2 a c).1.mul analyticAt_const
    · have hEq : (fun z => (S_Φ z).2.val a b) = fun z => ∑ c : Fin 2, (S_base z).2.val a c * S₀.2.val c b := by
        funext z; exact Matrix.mul_apply
      rw [hEq]
      exact Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        ((hSbase_prop y hy).2 a c).2.mul analyticAt_const
  let M_S : ℝ := 1 + (∑ a : Fin 2, ∑ b : Fin 2, (‖(S_Φ 0).1.val a b‖ + ‖(S_Φ 0).2.val a b‖))
  have hMS_pos : 0 < M_S := by
    have hnn : 0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, (‖(S_Φ 0).1.val a b‖ + ‖(S_Φ 0).2.val a b‖) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith only [hnn]
  have hS_cont : ∀ a b : Fin 2,
      ∀ᶠ y in 𝓝 (0 : Point), ‖(S_Φ y).1.val a b‖ ≤ M_S ∧ ‖(S_Φ y).2.val a b‖ ≤ M_S := by
    intro a b
    have h0_lift : (0 : Point) ∈ Metric.ball (0 : Point) r_lift := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_zero] using hrlift_pos
    have hsum1 : ‖(S_Φ 0).1.val a b‖ + ‖(S_Φ 0).2.val a b‖ ≤
        ∑ q : Fin 2, (‖(S_Φ 0).1.val a q‖ + ‖(S_Φ 0).2.val a q‖) :=
      Finset.single_le_sum (f := fun q => ‖(S_Φ 0).1.val a q‖ + ‖(S_Φ 0).2.val a q‖)
        (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ b)
    have hsum2 : (∑ q : Fin 2, (‖(S_Φ 0).1.val a q‖ + ‖(S_Φ 0).2.val a q‖)) ≤
        ∑ p : Fin 2, ∑ q : Fin 2, (‖(S_Φ 0).1.val p q‖ + ‖(S_Φ 0).2.val p q‖) :=
      Finset.single_le_sum (f := fun p => ∑ q : Fin 2, (‖(S_Φ 0).1.val p q‖ + ‖(S_Φ 0).2.val p q‖))
        (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ a)
    have hlt1 : ‖(S_Φ 0).1.val a b‖ < M_S := by
      have h0 : 0 ≤ ‖(S_Φ 0).2.val a b‖ := norm_nonneg _
      change _ < 1 + _
      linarith only [hsum1, hsum2, h0]
    have hlt2 : ‖(S_Φ 0).2.val a b‖ < M_S := by
      have h0 : 0 ≤ ‖(S_Φ 0).1.val a b‖ := norm_nonneg _
      change _ < 1 + _
      linarith only [hsum1, hsum2, h0]
    have h1 := ((hSΦ_an 0 h0_lift a b).1.continuousAt.norm).eventually (gt_mem_nhds hlt1)
    have h2 := ((hSΦ_an 0 h0_lift a b).2.continuousAt.norm).eventually (gt_mem_nhds hlt2)
    filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1.le, hy2.le⟩
  have hS_bd_nhds : ∀ᶠ y in 𝓝 (0 : Point),
      y ∈ Metric.ball (0 : Point) r_lift ∧
      ∀ a b : Fin 2, ‖(S_Φ y).1.val a b‖ ≤ M_S ∧ ‖(S_Φ y).2.val a b‖ ≤ M_S := by
    have hAll : ∀ᶠ y in 𝓝 (0 : Point), ∀ a : Fin 2, ∀ b : Fin 2,
        ‖(S_Φ y).1.val a b‖ ≤ M_S ∧ ‖(S_Φ y).2.val a b‖ ≤ M_S :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => hS_cont a b
    filter_upwards [(Metric.isOpen_ball (x := (0 : Point)) (ε := r_lift)).mem_nhds
      (by simpa only [Metric.mem_ball, dist_zero_right, norm_zero] using hrlift_pos), hAll] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  rcases Metric.mem_nhds_iff.mp hS_bd_nhds with ⟨r_bd, hrbd_pos, hrbd_sub⟩
  refine ⟨r_bd, M_S, S_Φ, hrbd_pos, hMS_pos, hSΦ0, fun y hy => ?_⟩
  have hyB : y ∈ Metric.ball (0 : Point) r_bd := by simpa only [Metric.mem_ball, dist_zero_right] using hy
  rcases hrbd_sub hyB with ⟨hy_lift, hSbd⟩
  have hy_iso : y ∈ Metric.ball (0 : Point) ρ_iso := Metric.ball_subset_ball hrlift_le hy_lift
  rcases hρiso_sub hy_iso with ⟨hΦy_tgt, hy_R1, hΦy_an, hpb_y⟩
  have h1 : ‖Φ y‖ < r_tgt := by simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hΦy_tgt
  have h2 : ‖Φ y‖ < r₂ / 5 := (lt_of_lt_of_le h1 (min_le_left _ _)).trans_le hrQ_le
  have h3 : ‖Φ y‖ < T₂ / 500 := lt_of_lt_of_le h1 (min_le_right _ _)
  exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hy_R1, h2, h3, by linarith only [h2, hr₂_pos, hr₂_le_R₂],
    hΦy_an, hpb_y, hSΦ_vec y hy_lift,
    fun a b => ⟨(hSΦ_an y hy_lift a b).1, (hSΦ_an y hy_lift a b).2, (hSbd a b).1, (hSbd a b).2⟩⟩


private theorem j6_curved_nat_overlap_cocycle
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (h42rep : T_4_2_flow_reparam)
    {Λ : ℂ} {g₁ g₂ : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ}
    {γ₁ γ₂ : Point → Point → ℂ → Point} {Φ : Point → Point} {S_Φ : Point → FullSpinGroup.Spin}
    {R₁ r₁ K₁ T₁ R₂ r₂ K₂ T₂ : ℝ}
    {P_LT₁ P_LT₂ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {c₁ c₁' c₂ c₂' : Bool × Bool} {w : Fin 5 → ℂ}
    {lam lam' s₂₁ τ₂₁ s₂₂ τ₂₂ : ℂ} {k₂ k₂' : Point} {w₂₁ w₂₂ : Fin 5 → ℂ}
    (hT₁_pos : 0 < T₁) (hT₂_pos : 0 < T₂)
    (hHit₁ : IsHitFlowData g₁ F₁ γ₁ R₁ r₁ K₁ T₁) (hRad₁ : IsRadialFrameOn g₁ R₁ F₁)
    (hTrans₁ : IsHitTransition F₁ γ₁ T₁ r₁ (Equiv.refl (Bool × Bool)) (hitTransition F₁ γ₁ T₁ r₁ (Equiv.refl (Bool × Bool))))
    (hP₁_ode : ∀ x k : Point, ‖x‖ < r₁ → ‖k‖ < K₁ →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₁)
        (fun t => j6EinsteinLTConn Λ g₁ F₁ (γ₁ x k t) (deriv (γ₁ x k) t)) (fun t => P_LT₁ x k t))
    (hHit₂ : IsHitFlowData g₂ F₂ γ₂ R₂ r₂ K₂ T₂) (hRad₂ : IsRadialFrameOn g₂ R₂ F₂)
    (hTrans₂ : IsHitTransition F₂ γ₂ T₂ r₂ (Equiv.refl (Bool × Bool)) (hitTransition F₂ γ₂ T₂ r₂ (Equiv.refl (Bool × Bool))))
    (hP₂_ode : ∀ x k : Point, ‖x‖ < r₂ → ‖k‖ < K₂ →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂)
        (fun t => j6EinsteinLTConn Λ g₂ F₂ (γ₂ x k t) (deriv (γ₂ x k) t)) (fun t => P_LT₂ x k t))
    (hRep₂ : ∀ (x k : Point) (τ a : ℂ), ‖x‖ < r₂ → ‖k‖ < K₂ → ‖τ‖ < T₂ →
      ‖γ₂ x k τ‖ < r₂ → ‖a • deriv (γ₂ x k) τ‖ < K₂ →
      (P_LT₂ x k τ).det = 1 ∧
      ∀ s : ℂ, ‖s‖ < T₂ → ‖τ + a * s‖ < T₂ →
        P_LT₂ (γ₂ x k τ) (a • deriv (γ₂ x k) τ) s * P_LT₂ x k τ = P_LT₂ x k (τ + a * s))
    (hw_chart : w ∈ canonChart r₁ c₁) (hwOv : w ∈ hitOverlap F₁ γ₁ T₁ r₁ c₁ c₁')
    (hlam_ne : lam ≠ 0) (hk₂_K : ‖k₂‖ < K₂) (hk₂_le : ‖k₂‖ ≤ 2) (hk₂_ge : 1 / 2 ≤ ‖k₂‖)
    (hΦy₁_r2 : ‖Φ (hitBase c₁ w)‖ < r₂ / 5) (hτ₂₁_bd : ‖τ₂₁‖ < 4 * T₂ / 500)
    (hhit21 : w₂₁ ∈ canonChart r₂ c₂ ∧ s₂₁ ≠ 0 ∧ canonHitAt F₂ γ₂ T₂ (Φ (hitBase c₁ w)) k₂ c₂ w₂₁ s₂₁ τ₂₁)
    (hΦy₁'_r2 : ‖Φ (hitBase c₁' (hitTransition F₁ γ₁ T₁ r₁ (Equiv.refl (Bool × Bool)) c₁ c₁' w))‖ < r₂ / 5)
    (hΦy₁'_an : AnalyticAt ℂ Φ (hitBase c₁' (hitTransition F₁ γ₁ T₁ r₁ (Equiv.refl (Bool × Bool)) c₁ c₁' w)))
    (hJF₁k₁' : (ActualNonlinearMetricPullback.jacobian Φ
        (hitBase c₁' (hitTransition F₁ γ₁ T₁ r₁ (Equiv.refl (Bool × Bool)) c₁ c₁' w))).mulVec
        (canonDir F₁ c₁' (hitTransition F₁ γ₁ T₁ r₁ (Equiv.refl (Bool × Bool)) c₁ c₁' w)) = lam' • k₂')
    (hk₂'_K : ‖k₂'‖ < K₂) (hk₂'_le : ‖k₂'‖ ≤ 2) (hτ₂₂_bd : ‖τ₂₂‖ < 4 * T₂ / 500)
    (hhit22 : w₂₂ ∈ canonChart r₂ c₂' ∧ s₂₂ ≠ 0 ∧
      canonHitAt F₂ γ₂ T₂ (Φ (hitBase c₁' (hitTransition F₁ γ₁ T₁ r₁ (Equiv.refl (Bool × Bool)) c₁ c₁' w)))
        k₂' c₂' w₂₂ s₂₂ τ₂₂)
    (hPush_t : ∀ t : ℂ, ‖t‖ < T₁ →
      ‖lam * t‖ < T₂ / 500 ∧ ‖lam * t‖ < T₂ ∧
      Φ (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t) = γ₂ (Φ (hitBase c₁ w)) k₂ (lam * t))
    (hStay_t : ∀ t : ℂ, ‖t‖ < T₁ →
      ‖γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t‖ < R₁ ∧
      ‖Φ (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t)‖ < R₂ ∧
      AnalyticAt ℂ Φ (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t) ∧
      ActualNonlinearMetricPullback.pullback Φ g₂ =ᶠ[𝓝 (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t)] g₁ ∧
      (∀ a b : Fin 2, AnalyticAt ℂ (fun z => (S_Φ z).1.val a b) (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t) ∧
        AnalyticAt ℂ (fun z => (S_Φ z).2.val a b) (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t)) ∧
      FullSpinGroup.vectorMatrix (S_Φ (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t)) =
        (F₂ (Φ (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t)))⁻¹ *
          ActualNonlinearMetricPullback.jacobian Φ (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t) *
          F₁ (γ₁ (hitBase c₁ w) (canonDir F₁ c₁ w) t)) :
    let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
    let φ₁ := hitTransition F₁ γ₁ T₁ r₁ e
    let φ₂_hit := hitTransition F₂ γ₂ T₂ r₂ e
    let y₁ := hitBase c₁ w
    let y₁' := hitBase c₁' (φ₁ c₁ c₁' w)
    w₂₁ ∈ hitOverlap F₂ γ₂ T₂ r₂ c₂ c₂' ∧
    w₂₂ = φ₂_hit c₂ c₂' w₂₁ ∧
    j2RayLTTransition (fun _ => 1) F₂ γ₂ P_LT₂ T₂ e φ₂_hit c₂ c₂' w₂₁ *
        (P_LT₂ (Φ y₁) k₂ τ₂₁ * i3FullSpinMatrix (S_Φ y₁)) =
      (P_LT₂ (Φ y₁') k₂' τ₂₂ * i3FullSpinMatrix (S_Φ y₁')) *
        j2RayLTTransition (fun _ => 1) F₁ γ₁ P_LT₁ T₁ e φ₁ c₁ c₁' w := by
  let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
  let φ₁ := hitTransition F₁ γ₁ T₁ r₁ e
  let φ₂_hit := hitTransition F₂ γ₂ T₂ r₂ e
  let w' := φ₁ c₁ c₁' w
  let y₁ := hitBase c₁ w
  let k₁ := canonDir F₁ c₁ w
  let y₁' := hitBase c₁' w'
  let τ₁ := hitTime F₁ γ₁ T₁ e φ₁ c₁ c₁' w
  let s₁ := hitSpeed F₁ γ₁ T₁ e φ₁ c₁ c₁' w
  have h1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := by apply Matrix.inv_eq_right_inv; simp
  have hTr1 := hTrans₁ c₁ c₁' w hwOv
  rcases hTr1.2 with ⟨s₁₀, τ₁₀, hHit1, hUniq1⟩
  have hτ₁_eq : τ₁ = τ₁₀ := by
    have hspec : ∃ s' : ℂ, canonHitAt F₁ γ₁ T₁ (hitBase (e c₁) w) (canonDir F₁ (e c₁) w) (e c₁') (φ₁ c₁ c₁' w) s' τ₁ :=
      Classical.epsilon_spec (p := fun t => ∃ s' : ℂ,
        canonHitAt F₁ γ₁ T₁ (hitBase (e c₁) w) (canonDir F₁ (e c₁) w) (e c₁') (φ₁ c₁ c₁' w) s' t) ⟨τ₁₀, s₁₀, hHit1⟩
    rcases hspec with ⟨s', hs'⟩
    exact (hUniq1 (φ₁ c₁ c₁' w) s' _ hTr1.1 hs').2
  have hHit1_exact : canonHitAt F₁ γ₁ T₁ y₁ k₁ c₁' w' s₁ τ₁ := by
    have hsp : ∃ τ' : ℂ, canonHitAt F₁ γ₁ T₁ (hitBase (e c₁) w) (canonDir F₁ (e c₁) w) (e c₁') (φ₁ c₁ c₁' w)
        (hitSpeed F₁ γ₁ T₁ e φ₁ c₁ c₁' w) τ' :=
      Classical.epsilon_spec (p := fun s' : ℂ => ∃ τ' : ℂ,
        canonHitAt F₁ γ₁ T₁ (hitBase (e c₁) w) (canonDir F₁ (e c₁) w) (e c₁') (φ₁ c₁ c₁' w) s' τ') ⟨s₁₀, τ₁₀, hHit1⟩
    rcases hsp with ⟨τ', hτ'⟩
    have hτ'_eq : τ' = τ₁ := ((hUniq1 (φ₁ c₁ c₁' w) _ τ' hTr1.1 hτ').2).trans hτ₁_eq.symm
    rw [hτ'_eq] at hτ'
    exact hτ'
  have hy₁_r₁ : ‖y₁‖ < r₁ := hw_chart.1
  have hk₁_K₁ : ‖k₁‖ < K₁ := j6_hit_kbound hHit₁ c₁ y₁ (hitDir w) hy₁_r₁ hw_chart.2.1 hw_chart.2.2
  have hr₂_pos : 0 < r₂ := hHit₂.1
  have hΦy₁_lt : ‖Φ y₁‖ < r₂ := j6_lt_of_lt_div_five hr₂_pos hΦy₁_r2
  have hΦy₁'_lt : ‖Φ y₁'‖ < r₂ := j6_lt_of_lt_div_five hr₂_pos hΦy₁'_r2
  let t₁ : ℂ := lam * τ₁
  have ht₁_bd : ‖t₁‖ < T₂ / 500 := (hPush_t τ₁ hHit1_exact.1).1
  have ht₁_T₂ : ‖t₁‖ < T₂ := (hPush_t τ₁ hHit1_exact.1).2.1
  have hσ_t₁ : γ₂ (Φ y₁) k₂ t₁ = Φ y₁' := by
    change γ₂ (Φ y₁) k₂ t₁ = Φ (hitBase c₁' w')
    rw [← hHit1_exact.2.1]; exact (hPush_t τ₁ hHit1_exact.1).2.2.symm
  let a₁ : ℂ := s₁ * lam' / lam
  have hσ_d_t₁ : deriv (γ₂ (Φ y₁) k₂) t₁ = a₁ • k₂' := by
    have hγ₁_d : HasDerivAt (γ₁ y₁ k₁) (deriv (γ₁ y₁ k₁) τ₁) τ₁ :=
      (j6_flow_differentiableAt_time (j6_hit_an hHit₁) hy₁_r₁ hk₁_K₁ hHit1_exact.1).hasDerivAt
    have hLHS : HasDerivAt (fun t => Φ (γ₁ y₁ k₁ t))
        ((ActualNonlinearMetricPullback.jacobian Φ y₁').mulVec (deriv (γ₁ y₁ k₁) τ₁)) τ₁ := by
      have h := hΦy₁'_an.differentiableAt.hasFDerivAt
      rw [← hHit1_exact.2.1] at h
      have hc := h.comp_hasDerivAt τ₁ hγ₁_d
      rwa [hHit1_exact.2.1, ← j6_jacobian_mulVec] at hc
    have hLHS_d : deriv (fun t => Φ (γ₁ y₁ k₁ t)) τ₁ =
        (ActualNonlinearMetricPullback.jacobian Φ y₁').mulVec (deriv (γ₁ y₁ k₁) τ₁) := hLHS.deriv
    have hRHS_d : deriv (fun t => γ₂ (Φ y₁) k₂ (lam * t)) τ₁ = lam • deriv (γ₂ (Φ y₁) k₂) t₁ := by
      have hlu : ‖lam * τ₁‖ < T₂ := ht₁_T₂
      have hd2 := (j6_flow_differentiableAt_time (j6_hit_an hHit₂) hΦy₁_lt hk₂_K hlu).hasDerivAt
      have hlin : HasDerivAt (fun t : ℂ => lam * t) (lam * 1) τ₁ := (hasDerivAt_id' τ₁).const_mul lam
      have hc := hd2.scomp τ₁ hlin
      change deriv (fun t => γ₂ (Φ y₁) k₂ (lam * t)) τ₁ = lam • deriv (γ₂ (Φ y₁) k₂) (lam * τ₁)
      simpa only [Function.comp_def, mul_one] using hc.deriv
    have hev : (fun t => Φ (γ₁ y₁ k₁ t)) =ᶠ[𝓝 τ₁] fun t => γ₂ (Φ y₁) k₂ (lam * t) :=
      Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := T₁)).mem_nhds
          (by simpa only [Metric.mem_ball, dist_zero_right] using hHit1_exact.1))
        fun t ht => (hPush_t t (by simpa only [Metric.mem_ball, dist_zero_right] using ht)).2.2
    have hEq : (ActualNonlinearMetricPullback.jacobian Φ y₁').mulVec (deriv (γ₁ y₁ k₁) τ₁) =
        lam • deriv (γ₂ (Φ y₁) k₂) t₁ := by
      rw [← hLHS_d, ← hRHS_d]
      exact hev.deriv_eq
    rw [hHit1_exact.2.2, Matrix.mulVec_smul, hJF₁k₁', smul_smul] at hEq
    calc deriv (γ₂ (Φ y₁) k₂) t₁ = lam⁻¹ • (lam • deriv (γ₂ (Φ y₁) k₂) t₁) := by
          rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
      _ = lam⁻¹ • ((s₁ * lam') • k₂') := by rw [← hEq]
      _ = a₁ • k₂' := by rw [smul_smul]; congr 1; simp only [a₁, div_eq_inv_mul, mul_comm, mul_left_comm]
  have ha₁_gt : 1 / 8 < ‖a₁‖ := by
    have hvel := (j6_hit_vel hHit₂ (Φ y₁) k₂ t₁ hΦy₁_lt hk₂_K ht₁_T₂).1
    have hlow : 1 / 4 < ‖deriv (γ₂ (Φ y₁) k₂) t₁‖ := by
      have h1 : ‖k₂‖ - ‖deriv (γ₂ (Φ y₁) k₂) t₁‖ ≤ ‖deriv (γ₂ (Φ y₁) k₂) t₁ - k₂‖ := by
        have h := norm_sub_norm_le k₂ (deriv (γ₂ (Φ y₁) k₂) t₁)
        rw [norm_sub_rev] at h; exact h
      linarith only [h1, hvel, hk₂_ge]
    rw [hσ_d_t₁, norm_smul] at hlow
    have hmul : ‖a₁‖ * ‖k₂'‖ ≤ ‖a₁‖ * 2 := mul_le_mul_of_nonneg_left hk₂'_le (norm_nonneg a₁)
    linarith only [hlow, hmul]
  have ha₁_ne : a₁ ≠ 0 := norm_pos_iff.mp (by linarith only [ha₁_gt])
  have ha₁inv_lt : ‖a₁⁻¹‖ < 8 := by
    rw [norm_inv, inv_lt_iff_one_lt_mul₀ (by linarith only [ha₁_gt])]
    linarith only [ha₁_gt]
  let t_end : ℂ := t₁ + a₁⁻¹ * τ₂₂
  have ht_end_bd : ‖t_end‖ < 33 * T₂ / 500 := by
    calc ‖t₁ + a₁⁻¹ * τ₂₂‖ ≤ ‖t₁‖ + ‖a₁⁻¹ * τ₂₂‖ := norm_add_le _ _
      _ = ‖t₁‖ + ‖a₁⁻¹‖ * ‖τ₂₂‖ := by rw [norm_mul a₁⁻¹ τ₂₂]
      _ < T₂ / 500 + 8 * (4 * T₂ / 500) := by
          have h1 : ‖a₁⁻¹‖ * ‖τ₂₂‖ < 8 * (4 * T₂ / 500) :=
            (mul_le_mul_of_nonneg_right ha₁inv_lt.le (norm_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left hτ₂₂_bd (by norm_num))
          linarith only [ht₁_bd, h1]
      _ = 33 * T₂ / 500 := by ring
  have ht_end_T₂ : ‖t_end‖ < T₂ := by linarith only [ht_end_bd, hT₂_pos]
  have hs₂₁_lt : ‖s₂₁‖ < 6 := by
    have hnd21 := j6_nullDir_norm_bounds c₂ (hitDir w₂₁) (by norm_num : (1 : ℝ) ≤ 2) hhit21.1.2.1.le hhit21.1.2.2.le
    have hF21 : ∀ a b : Index, ‖F₂ (hitBase c₂ w₂₁) a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 :=
      fun a b => (j6_hit_fclose hHit₂ _ hhit21.1.1 a b).1
    have hdiff21 := j6_frame_close_mulVec_bound hF21 (nullDir c₂ (hitDir w₂₁))
    have hcd_ge : 1 / 2 < ‖canonDir F₂ c₂ w₂₁‖ := by
      let p₂ : Index := (p1Hat c₂.1, p1Hat c₂.2)
      have h1 : ‖canonDir F₂ c₂ w₂₁ p₂ - 1‖ ≤ 4 / 25 := by
        have h2 : ‖canonDir F₂ c₂ w₂₁ - nullDir c₂ (hitDir w₂₁)‖ ≤ 4 / 25 := by
          change ‖(F₂ (hitBase c₂ w₂₁)).mulVec (nullDir c₂ (hitDir w₂₁)) - nullDir c₂ (hitDir w₂₁)‖ ≤ 4 / 25
          linarith only [hdiff21, hnd21.2]
        have hle := (norm_le_pi_norm (canonDir F₂ c₂ w₂₁ - nullDir c₂ (hitDir w₂₁)) p₂).trans h2
        rw [Pi.sub_apply, hnd21.1] at hle; exact hle
      have h2 : 1 - ‖canonDir F₂ c₂ w₂₁ p₂‖ ≤ ‖canonDir F₂ c₂ w₂₁ p₂ - 1‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (canonDir F₂ c₂ w₂₁ p₂)
        rw [norm_one, norm_sub_rev] at h; exact h
      exact lt_of_lt_of_le (by linarith only [h1, h2]) (norm_le_pi_norm _ p₂)
    have hvel := (j6_hit_vel hHit₂ (Φ y₁) k₂ τ₂₁ hΦy₁_lt hk₂_K hhit21.2.2.1).1
    have hup : ‖deriv (γ₂ (Φ y₁) k₂) τ₂₁‖ < 3 := by
      calc ‖deriv (γ₂ (Φ y₁) k₂) τ₂₁‖ = ‖(deriv (γ₂ (Φ y₁) k₂) τ₂₁ - k₂) + k₂‖ := by rw [sub_add_cancel]
        _ ≤ ‖deriv (γ₂ (Φ y₁) k₂) τ₂₁ - k₂‖ + ‖k₂‖ := norm_add_le _ _
        _ ≤ 1 / 100 + 2 := by linarith only [hvel, hk₂_le]
        _ < 3 := by norm_num
    rw [hhit21.2.2.2.2, norm_smul] at hup
    have hmul : ‖s₂₁‖ * (1 / 2) ≤ ‖s₂₁‖ * ‖canonDir F₂ c₂ w₂₁‖ :=
      mul_le_mul_of_nonneg_left hcd_ge.le (norm_nonneg s₂₁)
    linarith only [hup, hmul]
  let s_ov : ℂ := s₂₁ * (t_end - τ₂₁)
  have hs_ov_T₂ : ‖s_ov‖ < T₂ := by
    rw [norm_mul]
    have hdiff : ‖t_end - τ₂₁‖ < 37 * T₂ / 500 := by
      calc ‖t_end - τ₂₁‖ ≤ ‖t_end‖ + ‖τ₂₁‖ := norm_sub_le _ _
        _ < 33 * T₂ / 500 + 4 * T₂ / 500 := by linarith only [ht_end_bd, hτ₂₁_bd]
        _ = 37 * T₂ / 500 := by ring
    calc ‖s₂₁‖ * ‖t_end - τ₂₁‖ ≤ 6 * ‖t_end - τ₂₁‖ :=
          mul_le_mul_of_nonneg_right hs₂₁_lt.le (norm_nonneg _)
      _ < 6 * (37 * T₂ / 500) := mul_lt_mul_of_pos_left hdiff (by norm_num)
      _ < T₂ := by linarith only [hT₂_pos]
  have ha1_vel : a₁⁻¹ • deriv (γ₂ (Φ y₁) k₂) t₁ = k₂' := by
    rw [hσ_d_t₁, smul_smul, inv_mul_cancel₀ ha₁_ne, one_smul]
  have hRep_geo1 := h42rep g₂ γ₂ R₂ r₂ K₂ T₂
    (fun y hy => ⟨(j6_hit_reg hHit₂ y hy).1, (j6_hit_reg hHit₂ y hy).2.2⟩)
    (j6_hit_geo hHit₂) (j6_hit_stay hHit₂)
    (Φ y₁) k₂ t₁ a₁⁻¹ hΦy₁_lt hk₂_K ht₁_T₂
    (by rw [hσ_t₁]; exact hΦy₁'_lt) (by rw [ha1_vel]; exact hk₂'_K)
    τ₂₂ hhit22.2.2.1 ht_end_T₂
  rw [hσ_t₁, ha1_vel] at hRep_geo1
  have hσ_end : γ₂ (Φ y₁) k₂ t_end = hitBase c₂' w₂₂ := hRep_geo1.1.symm.trans hhit22.2.2.2.1
  have hσ_d_end : deriv (γ₂ (Φ y₁) k₂) t_end = (a₁ * s₂₂) • canonDir F₂ c₂' w₂₂ := by
    have h1 : a₁⁻¹ • deriv (γ₂ (Φ y₁) k₂) t_end = s₂₂ • canonDir F₂ c₂' w₂₂ :=
      hRep_geo1.2.symm.trans hhit22.2.2.2.2
    calc deriv (γ₂ (Φ y₁) k₂) t_end = a₁ • (a₁⁻¹ • deriv (γ₂ (Φ y₁) k₂) t_end) := by
          rw [smul_smul, mul_inv_cancel₀ ha₁_ne, one_smul]
      _ = (a₁ * s₂₂) • canonDir F₂ c₂' w₂₂ := by rw [h1, smul_smul]
  have hs21_vel : s₂₁⁻¹ • deriv (γ₂ (Φ y₁) k₂) τ₂₁ = canonDir F₂ c₂ w₂₁ := by
    rw [hhit21.2.2.2.2, smul_smul, inv_mul_cancel₀ hhit21.2.1, one_smul]
  have ht_comb : τ₂₁ + s₂₁⁻¹ * s_ov = t_end := by
    simp only [s_ov]; rw [← mul_assoc, inv_mul_cancel₀ hhit21.2.1, one_mul]; ring
  have hk21_K : ‖canonDir F₂ c₂ w₂₁‖ < K₂ :=
    j6_hit_kbound hHit₂ c₂ (hitBase c₂ w₂₁) (hitDir w₂₁) hhit21.1.1 hhit21.1.2.1 hhit21.1.2.2
  have hRep_geo2 := h42rep g₂ γ₂ R₂ r₂ K₂ T₂
    (fun y hy => ⟨(j6_hit_reg hHit₂ y hy).1, (j6_hit_reg hHit₂ y hy).2.2⟩)
    (j6_hit_geo hHit₂) (j6_hit_stay hHit₂)
    (Φ y₁) k₂ τ₂₁ s₂₁⁻¹ hΦy₁_lt hk₂_K hhit21.2.2.1
    (by rw [hhit21.2.2.2.1]; exact hhit21.1.1) (by rw [hs21_vel]; exact hk21_K)
    s_ov hs_ov_T₂ (by rw [ht_comb]; exact ht_end_T₂)
  rw [hhit21.2.2.2.1, hs21_vel, ht_comb] at hRep_geo2
  have hHit_ov : canonHitAt F₂ γ₂ T₂ (hitBase c₂ w₂₁) (canonDir F₂ c₂ w₂₁) c₂' w₂₂
      (s₂₁⁻¹ * (a₁ * s₂₂)) s_ov :=
    ⟨hs_ov_T₂, hRep_geo2.1.trans hσ_end, by rw [hRep_geo2.2, hσ_d_end, smul_smul]⟩
  have hw21_ov : w₂₁ ∈ hitOverlap F₂ γ₂ T₂ r₂ c₂ c₂' :=
    ⟨hhit21.1, w₂₂, hhit22.1, s₂₁⁻¹ * (a₁ * s₂₂), s_ov, hHit_ov⟩
  have hTr2 := hTrans₂ c₂ c₂' w₂₁ hw21_ov
  rcases hTr2.2 with ⟨s₂₀, τ₂₀, hHit2, hUniq2⟩
  have hφ2_eq : w₂₂ = φ₂_hit c₂ c₂' w₂₁ := (hUniq2 w₂₂ _ s_ov hhit22.1 hHit_ov).1
  have hτ20_eq : s_ov = τ₂₀ := (hUniq2 w₂₂ _ s_ov hhit22.1 hHit_ov).2
  have hτ2_time : hitTime F₂ γ₂ T₂ e φ₂_hit c₂ c₂' w₂₁ = s_ov := by
    have hspec : ∃ s' : ℂ, canonHitAt F₂ γ₂ T₂ (hitBase (e c₂) w₂₁) (canonDir F₂ (e c₂) w₂₁) (e c₂')
        (φ₂_hit c₂ c₂' w₂₁) s' (hitTime F₂ γ₂ T₂ e φ₂_hit c₂ c₂' w₂₁) :=
      Classical.epsilon_spec (p := fun t => ∃ s' : ℂ,
        canonHitAt F₂ γ₂ T₂ (hitBase (e c₂) w₂₁) (canonDir F₂ (e c₂) w₂₁) (e c₂') (φ₂_hit c₂ c₂' w₂₁) s' t)
      ⟨τ₂₀, s₂₀, hHit2⟩
    rcases hspec with ⟨s', hs'⟩
    exact ((hUniq2 (φ₂_hit c₂ c₂' w₂₁) s' _ hTr2.1 hs').2).trans hτ20_eq.symm
  have hPLT_rep1 := (hRep₂ (Φ y₁) k₂ t₁ a₁⁻¹ hΦy₁_lt hk₂_K ht₁_T₂
    (by rw [hσ_t₁]; exact hΦy₁'_lt) (by rw [ha1_vel]; exact hk₂'_K)).2 τ₂₂ hhit22.2.2.1 ht_end_T₂
  rw [hσ_t₁, ha1_vel] at hPLT_rep1
  have hPLT_rep2 := (hRep₂ (Φ y₁) k₂ τ₂₁ s₂₁⁻¹ hΦy₁_lt hk₂_K hhit21.2.2.1
    (by rw [hhit21.2.2.2.1]; exact hhit21.1.1) (by rw [hs21_vel]; exact hk21_K)).2 s_ov hs_ov_T₂
    (by rw [ht_comb]; exact ht_end_T₂)
  rw [hhit21.2.2.2.1, hs21_vel, ht_comb] at hPLT_rep2
  have hγ₁_diff_i : DifferentiableOn ℂ (γ₁ y₁ k₁) (Metric.ball (0 : ℂ) T₁) := fun s hs =>
    (j6_flow_differentiableAt_time (j6_hit_an hHit₁) hy₁_r₁ hk₁_K₁
      (by simpa only [Metric.mem_ball, dist_zero_right] using hs)).differentiableWithinAt
  have hγ₂_diff_i : DifferentiableOn ℂ (γ₂ (Φ y₁) k₂) (Metric.ball (0 : ℂ) T₂) := fun s hs =>
    (j6_flow_differentiableAt_time (j6_hit_an hHit₂) hΦy₁_lt hk₂_K
      (by simpa only [Metric.mem_ball, dist_zero_right] using hs)).differentiableWithinAt
  have hGauge := j6_isometry_frameConn_gauge hj6a hj2 hi3a hT₁_pos hT₂_pos
    (j6_hit_reg hHit₁) (j6_hit_reg hHit₂) hRad₁ hRad₂ hγ₁_diff_i hγ₂_diff_i
    ((j6_hit_geo hHit₁).2 y₁ k₁ hy₁_r₁ hk₁_K₁).1
    (fun s hs => by
      have hs' : ‖s‖ < T₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hs
      have hst := hStay_t s hs'
      have hpg := hPush_t s hs'
      exact ⟨hst.1, hst.2.1, hpg.2.1, hpg.2.2, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2⟩)
    (hP₁_ode y₁ k₁ hy₁_r₁ hk₁_K₁) (hP₂_ode (Φ y₁) k₂ hΦy₁_lt hk₂_K)
    (fun s hs => (hj6a.2.1 Λ g₂ F₂ R₂ (γ₂ (Φ y₁) k₂ s)
      (j6_hit_stay hHit₂ (Φ y₁) k₂ s hΦy₁_lt hk₂_K
        (by simpa only [Metric.mem_ball, dist_zero_right] using hs))
      (j6_hit_reg hHit₂) hRad₂ _).2.2.2.2)
    τ₁ hHit1_exact.1
  rw [hHit1_exact.2.1] at hGauge
  refine ⟨hw21_ov, hφ2_eq, ?_⟩
  simp only [j2RayLTTransition, Equiv.refl_apply, h1inv, Matrix.one_mul, Matrix.mul_one]
  change P_LT₂ (hitBase c₂ w₂₁) (canonDir F₂ c₂ w₂₁) (hitTime F₂ γ₂ T₂ e φ₂_hit c₂ c₂' w₂₁) *
      (P_LT₂ (Φ y₁) k₂ τ₂₁ * i3FullSpinMatrix (S_Φ y₁)) =
    (P_LT₂ (Φ y₁') k₂' τ₂₂ * i3FullSpinMatrix (S_Φ y₁')) * P_LT₁ y₁ k₁ τ₁
  rw [hτ2_time, ← Matrix.mul_assoc, hPLT_rep2, ← hPLT_rep1, Matrix.mul_assoc, ← hGauge, Matrix.mul_assoc]


private theorem j6_spinor_scale_p1 (u : Fin 2 → ℂ) (c : Bool) (hne : u (p1Hat c) ≠ 0) (a : Fin 2) :
    u a = u (p1Hat c) * p1Spinor c (u (p1Other c) / u (p1Hat c)) a := by
  unfold p1Spinor
  split_ifs with h
  · rw [h, mul_one]
  · have ha : a = p1Other c := by
      cases c <;> fin_cases a <;> simp_all [p1Hat, p1Other]
    rw [ha, mul_div_cancel₀ _ hne]

private theorem j6_curved_nat_source_setup
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (h42hit : T_4_2_hit_atlas)
    {Λ : ℂ} {g₁ g₂ : MetricField} {ρ' : ℝ}
    {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ Φ : Point → Point} {s_spin : FullSpinGroup.Spin}
    {F₂ : Point → Matrix Index Index ℂ} {R₂ r₂ T₂ r_Q : ℝ} {S_Q₂ : Point → FullSpinGroup.Spin}
    (hEin₁ : IsMarkedEinsteinGerm Λ g₁)
    (hIso : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ Φ s_spin)
    (hr₂_pos : 0 < r₂) (hr₂_le_R₂ : r₂ ≤ R₂) (hT₂_pos : 0 < T₂) (hrQ_le : r_Q ≤ r₂ / 5)
    (hRad₂ : IsRadialFrameOn g₂ R₂ F₂)
    (hSQ2_vec : ∀ y : Point, ‖y‖ < r_Q →
      FullSpinGroup.vectorMatrix (S_Q₂ y) =
        (F₂ y)⁻¹ * (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y)))
    (hΦ0_bd : ‖Φ 0‖ < min r_Q (T₂ / 500)) :
    ∃ w : ((Point → Matrix Index Index ℂ) × (Point → Point → ℂ → Point) ×
           (ℝ × ℝ × ℝ × ℝ × ℝ) × (Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)) ×
          ((ℝ × ℝ) × (Point → FullSpinGroup.Spin)),
      let F₁ := w.1.1
      let γ₁ := w.1.2.1
      let ρ₁_h := w.1.2.2.1.1
      let R₁ := w.1.2.2.1.2.1
      let r₁ := w.1.2.2.1.2.2.1
      let K₁ := w.1.2.2.1.2.2.2.1
      let T₁ := w.1.2.2.1.2.2.2.2
      let P_LT₁ := w.1.2.2.2
      let r_bd := w.2.1.1
      let M_S := w.2.1.2
      let S_Φ := w.2.2
      let e := Equiv.refl (Bool × Bool)
      let φ₁ := hitTransition F₁ γ₁ T₁ r₁ e
      0 < r₁ ∧ r₁ < r_bd ∧ R₁ < ρ₁_h ∧ 0 < T₁ ∧ T₁ ≤ T₂ / (500 * (16 * M_S ^ 2 + 1)) ∧ 0 < M_S ∧
      (∀ y : Point, ‖y‖ < ρ₁_h →
        (∀ a b, AnalyticAt ℂ (fun x => g₁ x a b) y) ∧ (∀ a b, g₁ y a b = g₁ y b a) ∧ (g₁ y).det ≠ 0) ∧
      IsHitFlowData g₁ F₁ γ₁ R₁ r₁ K₁ T₁ ∧
      IsRadialFrameOn g₁ R₁ F₁ ∧
      IsHitTransition F₁ γ₁ T₁ r₁ e φ₁ ∧
      (∀ x k : Point, ‖x‖ < r₁ → ‖k‖ < K₁ →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₁)
          (fun t => j6EinsteinLTConn Λ g₁ F₁ (γ₁ x k t) (deriv (γ₁ x k) t)) (fun t => P_LT₁ x k t)) ∧
      J2IsDescendedLTBundleCocycle (fun i => canonChart r₁ (e i))
        (fun i j => hitOverlap F₁ γ₁ T₁ r₁ (e i) (e j)) φ₁
        (j2RayLTTransition (fun _ => 1) F₁ γ₁ P_LT₁ T₁ e φ₁) ∧
      S_Φ 0 = S_Q₂ (Φ 0) * s_spin ∧
      (∀ y : Point, ‖y‖ < r_bd →
        ‖y‖ < R₁ ∧ ‖Φ y‖ < r₂ / 5 ∧ ‖Φ y‖ < T₂ / 500 ∧ ‖Φ y‖ < R₂ ∧
        AnalyticAt ℂ Φ y ∧ ActualNonlinearMetricPullback.pullback Φ g₂ =ᶠ[𝓝 y] g₁ ∧
        FullSpinGroup.vectorMatrix (S_Φ y) =
          (F₂ (Φ y))⁻¹ * ActualNonlinearMetricPullback.jacobian Φ y * F₁ y ∧
        ∀ a b : Fin 2,
          AnalyticAt ℂ (fun z => (S_Φ z).1.val a b) y ∧
          AnalyticAt ℂ (fun z => (S_Φ z).2.val a b) y ∧
          ‖(S_Φ y).1.val a b‖ ≤ M_S ∧ ‖(S_Φ y).2.val a b‖ ≤ M_S) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r₁ → ‖k‖ < K₁ → ‖t‖ < T₁ → ‖γ₁ x k t‖ < r_bd) := by
  rcases h42hit Λ g₁ hEin₁ with ⟨F₁, γ₁, ρ₁_h, R₁, K₁, T₁_h, h42⟩
  have hR₁_pos := h42.1
  have h3R₁T₁ := h42.2.1
  have hR₁ρ := h42.2.2.1
  have hK₁_pos := h42.2.2.2.1
  have hg₁_reg := h42.2.2.2.2.1
  have hFam₁ := h42.2.2.2.2.2.1
  have hγ₁_an := h42.2.2.2.2.2.2.1
  have hF₁_close := h42.2.2.2.2.2.2.2.1
  have hγ₁_vel := h42.2.2.2.2.2.2.2.2.1
  have hHit₁_full := h42.2.2.2.2.2.2.2.2.2.2.2.1
  have hTrans₁_all := h42.2.2.2.2.2.2.2.2.2.2.2.2
  have hRad₁_R₁ : IsRadialFrameOn g₁ R₁ F₁ := (hFam₁ R₁ T₁_h hR₁_pos le_rfl le_rfl).1
  rcases j6_curved_nat_spin_lift hj2 hIso hR₁_pos hr₂_pos hr₂_le_R₂ hrQ_le hRad₁_R₁ hRad₂ hSQ2_vec hΦ0_bd with
    ⟨r_bd, M_S, S_Φ, hSLp⟩
  have hrbd_pos := hSLp.1
  have hMS_pos := hSLp.2.1
  have hSΦ0 := hSLp.2.2.1
  have hΦ_on_bd := hSLp.2.2.2
  let M_lam : ℝ := 16 * M_S ^ 2
  have hMlam_pos : 0 < M_lam := by positivity
  let r_cap₁ : ℝ := r_bd / 2
  let T_cap₁ : ℝ := min (r_bd / (4 * (K₁ + 1))) (T₂ / (500 * (M_lam + 1)))
  have hrcap₁_pos : 0 < r_cap₁ := half_pos hrbd_pos
  have hTcap₁_pos : 0 < T_cap₁ := lt_min (div_pos hrbd_pos (by linarith only [hK₁_pos]))
    (div_pos hT₂_pos (by linarith only [hMlam_pos]))
  rcases hj6a.2.2.1 Λ g₁ hEin₁ F₁ γ₁ ρ₁_h R₁ K₁ T₁_h r_cap₁ T_cap₁ hR₁_pos h3R₁T₁ hR₁ρ hK₁_pos hrcap₁_pos hTcap₁_pos
      hg₁_reg hFam₁ hγ₁_an hF₁_close hγ₁_vel hHit₁_full hTrans₁_all with ⟨r₁, T₁, P_LT₁, hCocP⟩
  have hr₁_le := hCocP.1
  have hT₁_le := hCocP.2.1
  have hHit₁ := hCocP.2.2.1
  have hRad₁ := hCocP.2.2.2.1
  have hTrans₁ := hCocP.2.2.2.2.1
  have hP₁_ode := hCocP.2.2.2.2.2.2.1
  have hCoc₁ := hCocP.2.2.2.2.2.2.2.2
  have hr₁_pos : 0 < r₁ := hHit₁.1
  have hr₁_le_bd2 : r₁ ≤ r_bd / 2 := hr₁_le.trans (min_le_right _ _)
  have hr₁_lt_bd : r₁ < r_bd := by linarith only [hr₁_le_bd2, hrbd_pos]
  have hT₁_pos : 0 < T₁ := by have := hHit₁.2.1; linarith only [this, hr₁_pos]
  have hT₁_le_bd : T₁ ≤ r_bd / (4 * (K₁ + 1)) := (hT₁_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hT₁_le_T2 : T₁ ≤ T₂ / (500 * (M_lam + 1)) := (hT₁_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγ₁_stay_bd : ∀ (x k : Point) (t : ℂ), ‖x‖ < r₁ → ‖k‖ < K₁ → ‖t‖ < T₁ → ‖γ₁ x k t‖ < r_bd := by
    intro x k t hx hk ht
    have hbound : ∀ s ∈ Metric.ball (0 : ℂ) T₁, ‖deriv (γ₁ x k) s‖ ≤ K₁ + 1 := by
      intro s hs
      have hv := (j6_hit_vel hHit₁ x k s hx hk (by simpa only [Metric.mem_ball, dist_zero_right] using hs)).1
      calc ‖deriv (γ₁ x k) s‖ = ‖(deriv (γ₁ x k) s - k) + k‖ := by rw [sub_add_cancel]
        _ ≤ ‖deriv (γ₁ x k) s - k‖ + ‖k‖ := norm_add_le _ _
        _ ≤ 1 / 100 + K₁ := by linarith only [hv, hk]
        _ ≤ K₁ + 1 := by linarith only []
    have hmv := (convex_ball (0 : ℂ) T₁).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => j6_flow_differentiableAt_time (j6_hit_an hHit₁) hx hk
        (by simpa only [Metric.mem_ball, dist_zero_right] using hs))
      hbound (Metric.mem_ball_self hT₁_pos)
      (by simpa only [Metric.mem_ball, dist_zero_right] using ht)
    rw [((j6_hit_geo hHit₁).2 x k hx hk).1, sub_zero] at hmv
    have hTbd : (K₁ + 1) * ‖t‖ < r_bd / 4 := by
      have hK1 : (0 : ℝ) < K₁ + 1 := by linarith only [hK₁_pos]
      have h1 : (K₁ + 1) * T₁ ≤ r_bd / 4 := by
        rw [le_div_iff₀ (show (0 : ℝ) < 4 * (K₁ + 1) by linarith only [hK1])] at hT₁_le_bd
        linarith only [hT₁_le_bd]
      exact (mul_lt_mul_of_pos_left ht hK1).trans_le h1
    calc ‖γ₁ x k t‖ = ‖(γ₁ x k t - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖γ₁ x k t - x‖ + ‖x‖ := norm_add_le _ _
      _ < r_bd / 4 + r_bd / 2 := by linarith only [hmv, hTbd, hx, hr₁_le_bd2]
      _ < r_bd := by linarith only [hrbd_pos]
  exact ⟨((F₁, γ₁, (ρ₁_h, R₁, r₁, K₁, T₁), P_LT₁), ((r_bd, M_S), S_Φ)),
    hr₁_pos, hr₁_lt_bd, hR₁ρ, hT₁_pos, hT₁_le_T2, hMS_pos, hg₁_reg, hHit₁, hRad₁, hTrans₁,
    fun x k hx hk => (hP₁_ode x k hx hk).1, hCoc₁, hSΦ0, hΦ_on_bd, hγ₁_stay_bd⟩

private theorem j6_curved_nat_push_and_tau
    (h42uniq : T_4_2_geodesic_unique)
    {g₁ g₂ : MetricField} {F₁ F₂ : Point → Matrix Index Index ℂ}
    {γ₁ γ₂ : Point → Point → ℂ → Point} {Φ : Point → Point} {S_Φ : Point → FullSpinGroup.Spin}
    {ρ₁_h R₁ r₁ K₁ T₁ R₂ r₂ K₂ T₂_h T₂ r_bd M_S : ℝ}
    {τ₂_hit : Index → Point → Point → ℂ}
    {hw₂ : Bool × Bool → Point → ℂ × ℂ → (Fin 5 → ℂ)}
    {hs₂ hτ₂ : Bool × Bool → Point → ℂ × ℂ → ℂ}
    (hr₁_lt_bd : r₁ < r_bd) (hR₁ρ : R₁ < ρ₁_h)
    (hT₁_pos : 0 < T₁) (hT₁_le_T2 : T₁ ≤ T₂ / (500 * (16 * M_S ^ 2 + 1))) (hMS_pos : 0 < M_S)
    (hr₂_pos : 0 < r₂) (hT₂_pos : 0 < T₂) (hT₂_le_T₂h : T₂ ≤ T₂_h)
    (hg₁_reg : ∀ y : Point, ‖y‖ < ρ₁_h →
      (∀ a b, AnalyticAt ℂ (fun x => g₁ x a b) y) ∧ (∀ a b, g₁ y a b = g₁ y b a) ∧ (g₁ y).det ≠ 0)
    (hHit₁ : IsHitFlowData g₁ F₁ γ₁ R₁ r₁ K₁ T₁)
    (hHit₂ : IsHitFlowData g₂ F₂ γ₂ R₂ r₂ K₂ T₂)
    (hRad₂ : IsRadialFrameOn g₂ R₂ F₂)
    (hτ₂_prop : ∀ p : Index, ∀ x k : Point, ‖x‖ < R₂ → ‖k‖ < K₂ → 1 / 50 < ‖k p‖ →
      (∀ t t' : ℂ, ‖t‖ < T₂_h → ‖t'‖ < T₂_h → γ₂ x k t p = γ₂ x k t' p → t = t') ∧
      (2 * ‖x p‖ < ‖k p‖ * T₂_h →
        ‖τ₂_hit p x k‖ ≤ 2 * ‖x p‖ / ‖k p‖ ∧ γ₂ x k (τ₂_hit p x k) p = 0))
    (hwh_hits : ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ),
      ‖x‖ < r₂ / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
      hw₂ c x z ∈ canonChart r₂ c ∧ hs₂ c x z ≠ 0 ∧
      canonHitAt F₂ γ₂ T₂ x ((F₂ x).mulVec (nullDir c z)) c (hw₂ c x z) (hs₂ c x z) (hτ₂ c x z))
    (hΦ_on_bd : ∀ y : Point, ‖y‖ < r_bd →
      ‖y‖ < R₁ ∧ ‖Φ y‖ < r₂ / 5 ∧ ‖Φ y‖ < T₂ / 500 ∧ ‖Φ y‖ < R₂ ∧
      AnalyticAt ℂ Φ y ∧ ActualNonlinearMetricPullback.pullback Φ g₂ =ᶠ[𝓝 y] g₁ ∧
      FullSpinGroup.vectorMatrix (S_Φ y) =
        (F₂ (Φ y))⁻¹ * ActualNonlinearMetricPullback.jacobian Φ y * F₁ y ∧
      ∀ a b : Fin 2,
        AnalyticAt ℂ (fun z => (S_Φ z).1.val a b) y ∧
        AnalyticAt ℂ (fun z => (S_Φ z).2.val a b) y ∧
        ‖(S_Φ y).1.val a b‖ ≤ M_S ∧ ‖(S_Φ y).2.val a b‖ ≤ M_S)
    (hγ₁_stay_bd : ∀ (x k : Point) (t : ℂ), ‖x‖ < r₁ → ‖k‖ < K₁ → ‖t‖ < T₁ → ‖γ₁ x k t‖ < r_bd) :
    let κ₂ : Bool × Bool → (Fin 5 → ℂ) → Fin 2 → ℂ := fun c₁ w =>
      FullSpinGroup.spinorAction (S_Φ (hitBase c₁ w)).1 (p1Spinor c₁.1 (w 3))
    let π₂ : Bool × Bool → (Fin 5 → ℂ) → Fin 2 → ℂ := fun c₁ w =>
      FullSpinGroup.spinorAction (S_Φ (hitBase c₁ w)).2 (p1Spinor c₁.2 (w 4))
    let ζ₁ : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i w =>
      κ₂ i.1 w (p1Other i.2.1) / κ₂ i.1 w (p1Hat i.2.1)
    let ζ₂ : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i w =>
      π₂ i.1 w (p1Other i.2.2) / π₂ i.1 w (p1Hat i.2.2)
    let lam_fn : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i w =>
      κ₂ i.1 w (p1Hat i.2.1) * π₂ i.1 w (p1Hat i.2.2)
    let k₂_fn : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → Point := fun i w =>
      (F₂ (Φ (hitBase i.1 w))).mulVec (nullDir i.2 (ζ₁ i w, ζ₂ i w))
    let τ₂_fn : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i w =>
      hτ₂ i.2 (Φ (hitBase i.1 w)) (ζ₁ i w, ζ₂ i w)
    let U₁' : (Bool × Bool) × (Bool × Bool) → Set (Fin 5 → ℂ) := fun i =>
      {w | w ∈ canonChart r₁ i.1 ∧
        κ₂ i.1 w (p1Hat i.2.1) ≠ 0 ∧ π₂ i.1 w (p1Hat i.2.2) ≠ 0 ∧
        ‖ζ₁ i w‖ < 5 / 4 ∧ ‖ζ₂ i w‖ < 5 / 4}
    (∀ c₁ : Bool × Bool, IsOpen (canonChart r₁ c₁)) ∧
    (∀ c₁ a, DifferentiableOn ℂ (fun w => κ₂ c₁ w a) (canonChart r₁ c₁)) ∧
    (∀ c₁ a, DifferentiableOn ℂ (fun w => π₂ c₁ w a) (canonChart r₁ c₁)) ∧
    (∀ i, IsOpen (U₁' i)) ∧
    (∀ i, ∀ w ∈ U₁' i,
      lam_fn i w ≠ 0 ∧ ‖lam_fn i w‖ ≤ 16 * M_S ^ 2 ∧ ‖k₂_fn i w‖ < K₂ ∧
      (ActualNonlinearMetricPullback.jacobian Φ (hitBase i.1 w)).mulVec (canonDir F₁ i.1 w) =
        lam_fn i w • k₂_fn i w) ∧
    (∀ i, ∀ w ∈ U₁' i, ∀ t : ℂ, ‖t‖ < T₁ →
      ‖lam_fn i w * t‖ < T₂ / 500 ∧ ‖lam_fn i w * t‖ < T₂ ∧
      Φ (γ₁ (hitBase i.1 w) (canonDir F₁ i.1 w) t) =
        γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (lam_fn i w * t)) ∧
    (∀ i, ∀ w ∈ U₁' i,
      ‖k₂_fn i w‖ ≤ 2 ∧ 1 / 2 ≤ ‖k₂_fn i w‖ ∧
      1 / 2 < ‖k₂_fn i w (p1Hat i.2.1, p1Hat i.2.2)‖ ∧
      ‖τ₂_fn i w‖ ≤ 4 * ‖Φ (hitBase i.1 w)‖ ∧ ‖τ₂_fn i w‖ < 4 * T₂ / 500 ∧
      (Φ (hitBase i.1 w) = 0 → τ₂_fn i w = 0)) := by
  intro κ₂ π₂ ζ₁ ζ₂ lam_fn k₂_fn τ₂_fn U₁'
  let M_lam : ℝ := 16 * M_S ^ 2
  have hMlam_pos : 0 < M_lam := by positivity
  have hU₁_open : ∀ c₁ : Bool × Bool, IsOpen (canonChart r₁ c₁) := by
    intro c₁
    have hb : Continuous (hitBase c₁) := (j6_hitBase_differentiable c₁).continuous
    have h1 : IsOpen {w : Fin 5 → ℂ | ‖hitBase c₁ w‖ < r₁} := isOpen_lt hb.norm continuous_const
    have h2 : IsOpen {w : Fin 5 → ℂ | ‖w 3‖ < 2} := isOpen_lt (continuous_apply 3).norm continuous_const
    have h3 : IsOpen {w : Fin 5 → ℂ | ‖w 4‖ < 2} := isOpen_lt (continuous_apply 4).norm continuous_const
    exact h1.inter (h2.inter h3)
  have hκ₂_diff : ∀ c₁ a, DifferentiableOn ℂ (fun w => κ₂ c₁ w a) (canonChart r₁ c₁) := by
    intro c₁ a w hw
    have hΦy := hΦ_on_bd (hitBase c₁ w) (hw.1.trans hr₁_lt_bd)
    have hp_diff : ∀ b : Fin 2, DifferentiableAt ℂ (fun u : Fin 5 → ℂ => p1Spinor c₁.1 (u 3) b) w := by
      intro b; unfold p1Spinor; split_ifs
      · exact differentiableAt_const _
      · exact differentiableAt_pi.mp differentiableAt_id 3
    have hsum : DifferentiableAt ℂ (fun u : Fin 5 → ℂ =>
        ∑ b : Fin 2, (S_Φ (hitBase c₁ u)).1.val a b * p1Spinor c₁.1 (u 3) b) w :=
      DifferentiableAt.fun_sum fun b _ =>
        (((hΦy.2.2.2.2.2.2.2 a b).1.differentiableAt).comp w (j6_hitBase_differentiable c₁ w)).mul (hp_diff b)
    exact hsum.differentiableWithinAt
  have hπ₂_diff : ∀ c₁ a, DifferentiableOn ℂ (fun w => π₂ c₁ w a) (canonChart r₁ c₁) := by
    intro c₁ a w hw
    have hΦy := hΦ_on_bd (hitBase c₁ w) (hw.1.trans hr₁_lt_bd)
    have hp_diff : ∀ b : Fin 2, DifferentiableAt ℂ (fun u : Fin 5 → ℂ => p1Spinor c₁.2 (u 4) b) w := by
      intro b; unfold p1Spinor; split_ifs
      · exact differentiableAt_const _
      · exact differentiableAt_pi.mp differentiableAt_id 4
    have hsum : DifferentiableAt ℂ (fun u : Fin 5 → ℂ =>
        ∑ b : Fin 2, (S_Φ (hitBase c₁ u)).2.val a b * p1Spinor c₁.2 (u 4) b) w :=
      DifferentiableAt.fun_sum fun b _ =>
        (((hΦy.2.2.2.2.2.2.2 a b).2.1.differentiableAt).comp w (j6_hitBase_differentiable c₁ w)).mul (hp_diff b)
    exact hsum.differentiableWithinAt
  have hU₁'_open : ∀ i, IsOpen (U₁' i) := by
    intro i
    have h1 : IsOpen {w | w ∈ canonChart r₁ i.1 ∧ κ₂ i.1 w (p1Hat i.2.1) ≠ 0} :=
      (hκ₂_diff i.1 (p1Hat i.2.1)).continuousOn.isOpen_inter_preimage (hU₁_open i.1) isOpen_ne
    have h2 : IsOpen {w | w ∈ canonChart r₁ i.1 ∧ π₂ i.1 w (p1Hat i.2.2) ≠ 0} :=
      (hπ₂_diff i.1 (p1Hat i.2.2)).continuousOn.isOpen_inter_preimage (hU₁_open i.1) isOpen_ne
    have h12 : IsOpen ({w | w ∈ canonChart r₁ i.1 ∧ κ₂ i.1 w (p1Hat i.2.1) ≠ 0} ∩
        {w | w ∈ canonChart r₁ i.1 ∧ π₂ i.1 w (p1Hat i.2.2) ≠ 0}) := h1.inter h2
    have hζ₁_cont : ContinuousOn (fun w => ‖ζ₁ i w‖)
        ({w | w ∈ canonChart r₁ i.1 ∧ κ₂ i.1 w (p1Hat i.2.1) ≠ 0} ∩
          {w | w ∈ canonChart r₁ i.1 ∧ π₂ i.1 w (p1Hat i.2.2) ≠ 0}) :=
      (((hκ₂_diff i.1 (p1Other i.2.1)).continuousOn.mono fun _ h => h.1.1).div
        ((hκ₂_diff i.1 (p1Hat i.2.1)).continuousOn.mono fun _ h => h.1.1) fun _ h => h.1.2).norm
    have hζ₂_cont : ContinuousOn (fun w => ‖ζ₂ i w‖)
        ({w | w ∈ canonChart r₁ i.1 ∧ κ₂ i.1 w (p1Hat i.2.1) ≠ 0} ∩
          {w | w ∈ canonChart r₁ i.1 ∧ π₂ i.1 w (p1Hat i.2.2) ≠ 0}) :=
      (((hπ₂_diff i.1 (p1Other i.2.2)).continuousOn.mono fun _ h => h.1.1).div
        ((hπ₂_diff i.1 (p1Hat i.2.2)).continuousOn.mono fun _ h => h.1.1) fun _ h => h.2.2).norm
    have h3 := hζ₁_cont.isOpen_inter_preimage h12 (isOpen_Iio (a := (5 / 4 : ℝ)))
    have h4 := hζ₂_cont.isOpen_inter_preimage h12 (isOpen_Iio (a := (5 / 4 : ℝ)))
    have hEq : U₁' i =
        (({w | w ∈ canonChart r₁ i.1 ∧ κ₂ i.1 w (p1Hat i.2.1) ≠ 0} ∩
            {w | w ∈ canonChart r₁ i.1 ∧ π₂ i.1 w (p1Hat i.2.2) ≠ 0}) ∩ {w | ‖ζ₁ i w‖ < 5 / 4}) ∩
        (({w | w ∈ canonChart r₁ i.1 ∧ κ₂ i.1 w (p1Hat i.2.1) ≠ 0} ∩
            {w | w ∈ canonChart r₁ i.1 ∧ π₂ i.1 w (p1Hat i.2.2) ≠ 0}) ∩ {w | ‖ζ₂ i w‖ < 5 / 4}) := by
      ext w; simp only [U₁', Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h1, h3⟩, h4⟩, ⟨⟨h1, h2⟩, h1, h3⟩, h5⟩,
        fun ⟨⟨⟨⟨h1, h2⟩, _, h3⟩, h4⟩, _, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
    rw [hEq]; exact h3.inter h4
  have hPush_alg : ∀ i, ∀ w ∈ U₁' i,
      lam_fn i w ≠ 0 ∧ ‖lam_fn i w‖ ≤ M_lam ∧ ‖k₂_fn i w‖ < K₂ ∧
      (ActualNonlinearMetricPullback.jacobian Φ (hitBase i.1 w)).mulVec (canonDir F₁ i.1 w) =
        lam_fn i w • k₂_fn i w := by
    intro i w hw
    rcases hw with ⟨hwc, hκne, hπne, hζ₁, hζ₂⟩
    have hΦy := hΦ_on_bd (hitBase i.1 w) (hwc.1.trans hr₁_lt_bd)
    have hlam_ne : lam_fn i w ≠ 0 := mul_ne_zero hκne hπne
    have hκ_bd : ∀ a : Fin 2, ‖κ₂ i.1 w a‖ ≤ 4 * M_S := by
      intro a
      change ‖∑ b : Fin 2, (S_Φ (hitBase i.1 w)).1.val a b * p1Spinor i.1.1 (w 3) b‖ ≤ 4 * M_S
      calc ‖∑ b : Fin 2, (S_Φ (hitBase i.1 w)).1.val a b * p1Spinor i.1.1 (w 3) b‖
          ≤ ∑ b : Fin 2, ‖(S_Φ (hitBase i.1 w)).1.val a b * p1Spinor i.1.1 (w 3) b‖ := norm_sum_le _ _
        _ = ∑ b : Fin 2, ‖(S_Φ (hitBase i.1 w)).1.val a b‖ * ‖p1Spinor i.1.1 (w 3) b‖ := by
            simp only [norm_mul]
        _ ≤ ∑ _b : Fin 2, M_S * 2 := Finset.sum_le_sum fun b _ => by
            have hp : ‖p1Spinor i.1.1 (w 3) b‖ ≤ 2 := by
              unfold p1Spinor; split_ifs
              · norm_num
              · exact hwc.2.1.le
            exact mul_le_mul (hΦy.2.2.2.2.2.2.2 a b).2.2.1 hp (norm_nonneg _) hMS_pos.le
        _ = 4 * M_S := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
    have hπ_bd : ∀ a : Fin 2, ‖π₂ i.1 w a‖ ≤ 4 * M_S := by
      intro a
      change ‖∑ b : Fin 2, (S_Φ (hitBase i.1 w)).2.val a b * p1Spinor i.1.2 (w 4) b‖ ≤ 4 * M_S
      calc ‖∑ b : Fin 2, (S_Φ (hitBase i.1 w)).2.val a b * p1Spinor i.1.2 (w 4) b‖
          ≤ ∑ b : Fin 2, ‖(S_Φ (hitBase i.1 w)).2.val a b * p1Spinor i.1.2 (w 4) b‖ := norm_sum_le _ _
        _ = ∑ b : Fin 2, ‖(S_Φ (hitBase i.1 w)).2.val a b‖ * ‖p1Spinor i.1.2 (w 4) b‖ := by
            simp only [norm_mul]
        _ ≤ ∑ _b : Fin 2, M_S * 2 := Finset.sum_le_sum fun b _ => by
            have hp : ‖p1Spinor i.1.2 (w 4) b‖ ≤ 2 := by
              unfold p1Spinor; split_ifs
              · norm_num
              · exact hwc.2.2.le
            exact mul_le_mul (hΦy.2.2.2.2.2.2.2 a b).2.2.2 hp (norm_nonneg _) hMS_pos.le
        _ = 4 * M_S := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring
    have hlam_bd : ‖lam_fn i w‖ ≤ M_lam := by
      rw [norm_mul]
      calc ‖κ₂ i.1 w (p1Hat i.2.1)‖ * ‖π₂ i.1 w (p1Hat i.2.2)‖
          ≤ (4 * M_S) * (4 * M_S) := mul_le_mul (hκ_bd _) (hπ_bd _) (norm_nonneg _) (by positivity)
        _ = M_lam := by dsimp only [M_lam]; ring
    have hk₂_K : ‖k₂_fn i w‖ < K₂ :=
      j6_hit_kbound hHit₂ i.2 (Φ (hitBase i.1 w)) (ζ₁ i w, ζ₂ i w)
        (j6_lt_of_lt_div_five hr₂_pos hΦy.2.1) (by linarith only [hζ₁]) (by linarith only [hζ₂])
    have hspin_eq : spinCovector (κ₂ i.1 w) (π₂ i.1 w) = lam_fn i w • nullDir i.2 (ζ₁ i w, ζ₂ i w) := by
      funext p; rcases p with ⟨a, b⟩
      have hκp := j6_spinor_scale_p1 (κ₂ i.1 w) i.2.1 hκne a
      have hπp := j6_spinor_scale_p1 (π₂ i.1 w) i.2.2 hπne b
      simp only [spinCovector, Pi.smul_apply, smul_eq_mul, lam_fn, nullDir]
      rw [hκp, hπp]; ring
    have hF₂_det : (F₂ (Φ (hitBase i.1 w))).det ≠ 0 :=
      j6_frame_det_ne_zero (hRad₂.2 (Φ (hitBase i.1 w)) (by simpa only [Metric.mem_ball, dist_zero_right] using hΦy.2.2.2.1)).2.1
    have hJF₁ : ActualNonlinearMetricPullback.jacobian Φ (hitBase i.1 w) * F₁ (hitBase i.1 w) =
        F₂ (Φ (hitBase i.1 w)) * FullSpinGroup.vectorMatrix (S_Φ (hitBase i.1 w)) := by
      rw [hΦy.2.2.2.2.2.2.1, ← Matrix.mul_assoc (F₂ _), ← Matrix.mul_assoc (F₂ _),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF₂_det), Matrix.one_mul]
    have hmul : (ActualNonlinearMetricPullback.jacobian Φ (hitBase i.1 w)).mulVec (canonDir F₁ i.1 w) =
        lam_fn i w • k₂_fn i w := by
      unfold canonDir k₂_fn
      rw [Matrix.mulVec_mulVec, hJF₁, ← Matrix.mulVec_mulVec]
      have hact : (FullSpinGroup.vectorMatrix (S_Φ (hitBase i.1 w))).mulVec (nullDir i.1 (hitDir w)) =
          spinCovector (κ₂ i.1 w) (π₂ i.1 w) :=
        FullSpinGroup.vectorAction_product_coordinates (S_Φ (hitBase i.1 w)) (p1Spinor i.1.1 (w 3)) (p1Spinor i.1.2 (w 4))
      rw [hact, hspin_eq, Matrix.mulVec_smul]
    exact ⟨hlam_ne, hlam_bd, hk₂_K, hmul⟩
  have hPush_geo : ∀ i, ∀ w ∈ U₁' i, ∀ t : ℂ, ‖t‖ < T₁ →
      ‖lam_fn i w * t‖ < T₂ / 500 ∧ ‖lam_fn i w * t‖ < T₂ ∧
      Φ (γ₁ (hitBase i.1 w) (canonDir F₁ i.1 w) t) =
        γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (lam_fn i w * t) := by
    intro i w hw
    rcases hPush_alg i w hw with ⟨_, hlam_bd, hk₂_K, hJF₁k₁⟩
    have hy₁_r₁ : ‖hitBase i.1 w‖ < r₁ := hw.1.1
    have hk₁_K₁ : ‖canonDir F₁ i.1 w‖ < K₁ :=
      j6_hit_kbound hHit₁ i.1 (hitBase i.1 w) (hitDir w) hy₁_r₁ hw.1.2.1 hw.1.2.2
    have hΦy₁ := hΦ_on_bd (hitBase i.1 w) (hy₁_r₁.trans hr₁_lt_bd)
    have hΦy₁_r2 : ‖Φ (hitBase i.1 w)‖ < r₂ := j6_lt_of_lt_div_five hr₂_pos hΦy₁.2.1
    have hlamT : ∀ t : ℂ, ‖t‖ < T₁ → ‖lam_fn i w * t‖ < T₂ / 500 := by
      intro t ht
      rw [norm_mul]
      have h1 : M_lam * T₁ ≤ M_lam * (T₂ / (500 * (M_lam + 1))) :=
        mul_le_mul_of_nonneg_left hT₁_le_T2 hMlam_pos.le
      have h2 : M_lam * (T₂ / (500 * (M_lam + 1))) < T₂ / 500 := by
        have hpos : (0 : ℝ) < 500 * (M_lam + 1) := by positivity
        rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num)]
        have hstep : M_lam * T₂ * 500 + 500 * T₂ = T₂ * (500 * (M_lam + 1)) := by ring
        linarith only [hstep, hT₂_pos]
      calc ‖lam_fn i w‖ * ‖t‖ ≤ M_lam * ‖t‖ := mul_le_mul_of_nonneg_right hlam_bd (norm_nonneg _)
        _ < M_lam * T₁ := mul_lt_mul_of_pos_left ht hMlam_pos
        _ < T₂ / 500 := lt_of_le_of_lt h1 h2
    have hγ₁_diff : DifferentiableOn ℂ (γ₁ (hitBase i.1 w) (canonDir F₁ i.1 w)) (Metric.ball (0 : ℂ) T₁) :=
      fun s hs => (j6_flow_differentiableAt_time (j6_hit_an hHit₁) hy₁_r₁ hk₁_K₁
        (by simpa only [Metric.mem_ball, dist_zero_right] using hs)).differentiableWithinAt
    have hf₂_diff : DifferentiableOn ℂ (fun s => γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (lam_fn i w * s))
        (Metric.ball (0 : ℂ) T₁) := by
      intro s hs
      have hsT : ‖lam_fn i w * s‖ < T₂ :=
        (hlamT s (by simpa only [Metric.mem_ball, dist_zero_right] using hs)).trans (by linarith only [hT₂_pos])
      have hd2 := j6_flow_differentiableAt_time (j6_hit_an hHit₂) hΦy₁_r2 hk₂_K hsT
      exact (hd2.comp s ((differentiableAt_id (x := s)).const_mul (lam_fn i w))).differentiableWithinAt
    have hEqOn := j6_isometry_geodesic_pushforward h42uniq
      Metric.isOpen_ball (convex_ball (0 : ℂ) T₁).isPreconnected
      (Metric.mem_ball_self hT₁_pos)
      (j6_hit_reg hHit₂) hγ₁_diff hf₂_diff
      (fun s hs => by
        have hs' : ‖s‖ < T₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hs
        have hstay := hγ₁_stay_bd _ _ s hy₁_r₁ hk₁_K₁ hs'
        have hΦs := hΦ_on_bd _ hstay
        exact ⟨hΦs.2.2.2.2.1, hΦs.2.2.2.2.2.1, (hg₁_reg _ (hΦs.1.trans hR₁ρ)).2.2, hΦs.2.2.2.1,
          ((j6_hit_geo hHit₁).2 _ _ hy₁_r₁ hk₁_K₁).2.2 s hs'⟩)
      (fun s hs => by
        have hs' : ‖s‖ < T₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hs
        have hls : ‖lam_fn i w * s‖ < T₂ := (hlamT s hs').trans (by linarith only [hT₂_pos])
        refine ⟨j6_hit_stay hHit₂ _ _ _ hΦy₁_r2 hk₂_K hls, ?_⟩
        have hd1 : ∀ u ∈ Metric.ball (0 : ℂ) T₁,
            deriv (fun t => γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (lam_fn i w * t)) u =
              lam_fn i w • deriv (γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w)) (lam_fn i w * u) := by
          intro u hu
          have hlu : ‖lam_fn i w * u‖ < T₂ :=
            (hlamT u (by simpa only [Metric.mem_ball, dist_zero_right] using hu)).trans (by linarith only [hT₂_pos])
          have hd2 := (j6_flow_differentiableAt_time (j6_hit_an hHit₂) hΦy₁_r2 hk₂_K hlu).hasDerivAt
          have hc := hd2.scomp u ((hasDerivAt_id' u).const_mul (lam_fn i w))
          simpa only [Function.comp_def, mul_one] using hc.deriv
        have hγ₂dd := ((j6_hit_geo hHit₂).2 (Φ (hitBase i.1 w)) (k₂_fn i w) hΦy₁_r2 hk₂_K).2.2
          (lam_fn i w * s) hls
        have hc2 := (hγ₂dd.scomp s ((hasDerivAt_id' s).const_mul (lam_fn i w))).const_smul (lam_fn i w)
        have hev : deriv (fun t => γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (lam_fn i w * t)) =ᶠ[𝓝 s]
            fun u => lam_fn i w • deriv (γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w)) (lam_fn i w * u) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) hd1
        refine (hc2.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [hd1 s hs]
        funext m
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_one, christoffelAction, mul_neg, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => by ring)
      (by simp only [((j6_hit_geo hHit₁).2 _ _ hy₁_r₁ hk₁_K₁).1,
        ((j6_hit_geo hHit₂).2 _ _ hΦy₁_r2 hk₂_K).1, mul_zero])
      (by
        have hd0 : deriv (fun t => γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (lam_fn i w * t)) 0 =
            lam_fn i w • k₂_fn i w := by
          have h0 : lam_fn i w * (0 : ℂ) = 0 := mul_zero _
          have hd2 : HasDerivAt (γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w))
              (deriv (γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w)) (lam_fn i w * 0)) (lam_fn i w * 0) :=
            (j6_flow_differentiableAt_time (j6_hit_an hHit₂) hΦy₁_r2 hk₂_K
              (by rw [h0, norm_zero]; exact hT₂_pos)).hasDerivAt
          have hc := hd2.scomp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_mul (lam_fn i w))
          have hd2_0 : deriv (γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w)) 0 = k₂_fn i w :=
            ((j6_hit_geo hHit₂).2 _ _ hΦy₁_r2 hk₂_K).2.1
          simpa only [Function.comp_def, h0, hd2_0, mul_one] using hc.deriv
        rw [((j6_hit_geo hHit₁).2 _ _ hy₁_r₁ hk₁_K₁).1,
          ((j6_hit_geo hHit₁).2 _ _ hy₁_r₁ hk₁_K₁).2.1, hJF₁k₁, hd0])
    intro t ht
    have hlt := hlamT t ht
    exact ⟨hlt, hlt.trans (by linarith only [hT₂_pos]), hEqOn (by simpa only [Metric.mem_ball, dist_zero_right] using ht)⟩
  have hτ₂_bd : ∀ i, ∀ w ∈ U₁' i,
      ‖k₂_fn i w‖ ≤ 2 ∧ 1 / 2 ≤ ‖k₂_fn i w‖ ∧
      1 / 2 < ‖k₂_fn i w (p1Hat i.2.1, p1Hat i.2.2)‖ ∧
      ‖τ₂_fn i w‖ ≤ 4 * ‖Φ (hitBase i.1 w)‖ ∧ ‖τ₂_fn i w‖ < 4 * T₂ / 500 ∧
      (Φ (hitBase i.1 w) = 0 → τ₂_fn i w = 0) := by
    intro i w hw
    have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
    have hΦy_r2 : ‖Φ (hitBase i.1 w)‖ < r₂ := j6_lt_of_lt_div_five hr₂_pos hΦy.2.1
    have hnd := j6_nullDir_norm_bounds i.2 (ζ₁ i w, ζ₂ i w) (by norm_num : (1 : ℝ) ≤ 5 / 4) hw.2.2.2.1.le hw.2.2.2.2.le
    have hFcl : ∀ a b : Index, ‖F₂ (Φ (hitBase i.1 w)) a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 :=
      fun a b => (j6_hit_fclose hHit₂ _ hΦy_r2 a b).1
    have hdiff := j6_frame_close_mulVec_bound hFcl (nullDir i.2 (ζ₁ i w, ζ₂ i w))
    have hdiff_le : ‖k₂_fn i w - nullDir i.2 (ζ₁ i w, ζ₂ i w)‖ ≤ 2 / 25 := by
      change ‖(F₂ (Φ (hitBase i.1 w))).mulVec (nullDir i.2 (ζ₁ i w, ζ₂ i w)) - nullDir i.2 (ζ₁ i w, ζ₂ i w)‖ ≤ 2 / 25
      linarith only [hdiff, hnd.2]
    have hk_le : ‖k₂_fn i w‖ ≤ 2 := by
      calc ‖k₂_fn i w‖ = ‖(k₂_fn i w - nullDir i.2 (ζ₁ i w, ζ₂ i w)) + nullDir i.2 (ζ₁ i w, ζ₂ i w)‖ := by rw [sub_add_cancel]
        _ ≤ ‖k₂_fn i w - nullDir i.2 (ζ₁ i w, ζ₂ i w)‖ + ‖nullDir i.2 (ζ₁ i w, ζ₂ i w)‖ := norm_add_le _ _
        _ ≤ 2 / 25 + 5 / 4 * (5 / 4) := by linarith only [hdiff_le, hnd.2]
        _ ≤ 2 := by norm_num
    let p₂ : Index := (p1Hat i.2.1, p1Hat i.2.2)
    have hkp_gt : 1 / 2 < ‖k₂_fn i w p₂‖ := by
      have h1 : ‖k₂_fn i w p₂ - 1‖ ≤ 2 / 25 := by
        have hle := (norm_le_pi_norm (k₂_fn i w - nullDir i.2 (ζ₁ i w, ζ₂ i w)) p₂).trans hdiff_le
        rw [Pi.sub_apply, hnd.1] at hle; exact hle
      have h2 : 1 - ‖k₂_fn i w p₂‖ ≤ ‖k₂_fn i w p₂ - 1‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (k₂_fn i w p₂)
        rw [norm_one, norm_sub_rev] at h; exact h
      linarith only [h1, h2]
    have hk_ge : 1 / 2 ≤ ‖k₂_fn i w‖ := le_trans hkp_gt.le (norm_le_pi_norm (k₂_fn i w) p₂)
    have hhit := hwh_hits (Φ (hitBase i.1 w)) i.2 (ζ₁ i w, ζ₂ i w) hΦy.2.1 hw.2.2.2.1 hw.2.2.2.2
    have hkp_50 : 1 / 50 < ‖k₂_fn i w p₂‖ := by linarith only [hkp_gt]
    have hk₂_K : ‖k₂_fn i w‖ < K₂ := (hPush_alg i w hw).2.2.1
    have hτp := hτ₂_prop p₂ (Φ (hitBase i.1 w)) (k₂_fn i w) hΦy.2.2.2.1 hk₂_K hkp_50
    have hcond : 2 * ‖Φ (hitBase i.1 w) p₂‖ < ‖k₂_fn i w p₂‖ * T₂_h := by
      have h1 : ‖Φ (hitBase i.1 w) p₂‖ ≤ ‖Φ (hitBase i.1 w)‖ := norm_le_pi_norm _ p₂
      have h2 : 2 * ‖Φ (hitBase i.1 w)‖ < (1 / 2) * T₂ := by linarith only [hΦy.2.2.1, hT₂_pos]
      have h3 : (1 / 2) * T₂ ≤ ‖k₂_fn i w p₂‖ * T₂ := mul_le_mul_of_nonneg_right hkp_gt.le hT₂_pos.le
      have h4 : ‖k₂_fn i w p₂‖ * T₂ ≤ ‖k₂_fn i w p₂‖ * T₂_h :=
        mul_le_mul_of_nonneg_left hT₂_le_T₂h (norm_nonneg _)
      linarith only [h1, h2, h3, h4]
    have hτ_hit_spec := hτp.2 hcond
    have hτ_le4 : ‖τ₂_hit p₂ (Φ (hitBase i.1 w)) (k₂_fn i w)‖ ≤ 4 * ‖Φ (hitBase i.1 w)‖ := by
      have h1 : ‖Φ (hitBase i.1 w) p₂‖ ≤ ‖Φ (hitBase i.1 w)‖ := norm_le_pi_norm _ p₂
      have h2 : 2 * ‖Φ (hitBase i.1 w) p₂‖ / ‖k₂_fn i w p₂‖ ≤ 4 * ‖Φ (hitBase i.1 w)‖ := by
        rw [div_le_iff₀ (by linarith only [hkp_gt])]
        have h3 : 4 * ‖Φ (hitBase i.1 w)‖ * (1 / 2) ≤ 4 * ‖Φ (hitBase i.1 w)‖ * ‖k₂_fn i w p₂‖ :=
          mul_le_mul_of_nonneg_left hkp_gt.le (by linarith only [norm_nonneg (Φ (hitBase i.1 w))])
        linarith only [h1, h3]
      exact hτ_hit_spec.1.trans h2
    have hτ_eq : τ₂_fn i w = τ₂_hit p₂ (Φ (hitBase i.1 w)) (k₂_fn i w) := by
      apply hτp.1 (τ₂_fn i w) (τ₂_hit p₂ (Φ (hitBase i.1 w)) (k₂_fn i w))
        (hhit.2.2.1.trans_le hT₂_le_T₂h) (by linarith only [hτ_le4, hΦy.2.2.1, hT₂_pos, hT₂_le_T₂h])
      rw [hhit.2.2.2.1, hτ_hit_spec.2]
      simp only [hitBase, p₂, ↓reduceIte]
    have hτ_bd4 : ‖τ₂_fn i w‖ ≤ 4 * ‖Φ (hitBase i.1 w)‖ := hτ_eq ▸ hτ_le4
    refine ⟨hk_le, hk_ge, hkp_gt, hτ_bd4, by linarith only [hτ_bd4, hΦy.2.2.1], fun h0 => ?_⟩
    have hle0 : ‖τ₂_fn i w‖ ≤ 0 := by simpa only [h0, norm_zero, mul_zero] using hτ_bd4
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  exact ⟨hU₁_open, hκ₂_diff, hπ₂_diff, hU₁'_open, hPush_alg, hPush_geo, hτ₂_bd⟩


private theorem j6_curved_bundle_naturality
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (h42hit : T_4_2_hit_atlas)
    (h42rep : T_4_2_flow_reparam)
    (h42uniq : T_4_2_geodesic_unique)
    {Λ : ℂ} {ι κ : Type} {g₁ g₂ : MetricField} {ρ' : ℝ}
    {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    {comp : OpPhysicalComparison ι κ}
    {F₂ : Point → Matrix Index Index ℂ} {γ₂ : Point → Point → ℂ → Point}
    {R₂ r₂ K₂ T₂_h T₂ : ℝ} {P_LT₂ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ}
    {τ₂_hit : Index → Point → Point → ℂ}
    {hw₂ : Bool × Bool → Point → ℂ × ℂ → (Fin 5 → ℂ)}
    {hs₂ hτ₂ : Bool × Bool → Point → ℂ × ℂ → ℂ}
    {S_Q₂ : Point → FullSpinGroup.Spin} {r_Q : ℝ}
    (hEin₁ : IsMarkedEinsteinGerm Λ g₁)
    (hIso : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ comp.affHom.base comp.spin)
    (hr₂_pos : 0 < r₂) (hr₂_le_R₂ : r₂ ≤ R₂) (hT₂_pos : 0 < T₂) (hT₂_le_T₂h : T₂ ≤ T₂_h)
    (hHit₂ : IsHitFlowData g₂ F₂ γ₂ R₂ r₂ K₂ T₂)
    (hRad₂ : IsRadialFrameOn g₂ R₂ F₂)
    (hTrans₂ : IsHitTransition F₂ γ₂ T₂ r₂ (Equiv.refl (Bool × Bool)) (hitTransition F₂ γ₂ T₂ r₂ (Equiv.refl (Bool × Bool))))
    (hP₂_diff : ∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT₂ q.1 q.2.1 q.2.2 a b)
      (flowDom r₂ K₂ T₂))
    (hP₂_ode : ∀ x k : Point, ‖x‖ < r₂ → ‖k‖ < K₂ →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂)
        (fun t => j6EinsteinLTConn Λ g₂ F₂ (γ₂ x k t) (deriv (γ₂ x k) t)) (fun t => P_LT₂ x k t) ∧
      ∀ t : ℂ, ‖t‖ < T₂ →
        j3PullbackTwoForm (P_LT₂ x k t) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
        j3PushforwardContraTwoForm (P_LT₂ x k t) (i3InfinityContra (Λ / 6)) =
          i3InfinityContra (Λ / 6))
    (hRep₂ : ∀ (x k : Point) (τ a : ℂ), ‖x‖ < r₂ → ‖k‖ < K₂ → ‖τ‖ < T₂ →
      ‖γ₂ x k τ‖ < r₂ → ‖a • deriv (γ₂ x k) τ‖ < K₂ →
      (P_LT₂ x k τ).det = 1 ∧
      ∀ s : ℂ, ‖s‖ < T₂ → ‖τ + a * s‖ < T₂ →
        P_LT₂ (γ₂ x k τ) (a • deriv (γ₂ x k) τ) s * P_LT₂ x k τ = P_LT₂ x k (τ + a * s))
    (hCoc₂ : J2IsDescendedLTBundleCocycle (fun i => canonChart r₂ i)
      (fun i j => hitOverlap F₂ γ₂ T₂ r₂ i j)
      (hitTransition F₂ γ₂ T₂ r₂ (Equiv.refl (Bool × Bool)))
      (j2RayLTTransition (fun _ => 1) F₂ γ₂ P_LT₂ T₂ (Equiv.refl (Bool × Bool))
        (hitTransition F₂ γ₂ T₂ r₂ (Equiv.refl (Bool × Bool)))))
    (hτ₂_prop : ∀ p : Index, ∀ x k : Point, ‖x‖ < R₂ → ‖k‖ < K₂ → 1 / 50 < ‖k p‖ →
      (∀ t t' : ℂ, ‖t‖ < T₂_h → ‖t'‖ < T₂_h → γ₂ x k t p = γ₂ x k t' p → t = t') ∧
      (2 * ‖x p‖ < ‖k p‖ * T₂_h →
        ‖τ₂_hit p x k‖ ≤ 2 * ‖x p‖ / ‖k p‖ ∧ γ₂ x k (τ₂_hit p x k) p = 0))
    (hwh_diff : ∀ c : Bool × Bool, DifferentiableOn ℂ
      (fun q : Point × (ℂ × ℂ) => (hw₂ c q.1 q.2, hs₂ c q.1 q.2, hτ₂ c q.1 q.2))
      {q | ‖q.1‖ < R₂ / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4})
    (hwh_hits : ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ),
      ‖x‖ < r₂ / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
      hw₂ c x z ∈ canonChart r₂ c ∧ hs₂ c x z ≠ 0 ∧
      canonHitAt F₂ γ₂ T₂ x ((F₂ x).mulVec (nullDir c z)) c (hw₂ c x z) (hs₂ c x z) (hτ₂ c x z))
    (hrQ_pos : 0 < r_Q) (hrQ_le : r_Q ≤ r₂ / 5) (hSQ2_0 : S_Q₂ 0 = 1)
    (hSQ2_diff : ∀ a b : Fin 2,
      DifferentiableOn ℂ (fun y => (S_Q₂ y).1.val a b) (Metric.ball (0 : Point) r_Q) ∧
      DifferentiableOn ℂ (fun y => (S_Q₂ y).2.val a b) (Metric.ball (0 : Point) r_Q))
    (hSQ2_all : ∀ y : Point, ‖y‖ < r_Q →
      φ₂ (ψ₂ y) = y ∧
      FullSpinGroup.vectorMatrix (S_Q₂ y) =
        (F₂ y)⁻¹ * (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y)))
    (hΦ0_bd : ‖comp.affHom.base 0‖ < min r_Q (T₂ / 500)) :
    let L := j3InducedLTMatrix comp
    ∃ (F₁ : Point → Matrix Index Index ℂ) (γ₁ : Point → Point → ℂ → Point)
      (ρ₁ r₁ K₁ T₁ : ℝ) (P_LT₁ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (F₂' : Point → Matrix Index Index ℂ) (γ₂' : Point → Point → ℂ → Point)
      (ρ₂' r₂' K₂' T₂' : ℝ) (P_LT₂' : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (U₁' : (Bool × Bool) × (Bool × Bool) → Set (Fin 5 → ℂ))
      (f_ray : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (B : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (r_Q' : ℝ) (S_Φ S_Q₂' : Point → FullSpinGroup.Spin),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ₁ := hitTransition F₁ γ₁ T₁ r₁ e
      let U₁ := fun i => canonChart r₁ (e i)
      let O_hit₁ := fun i j => hitOverlap F₁ γ₁ T₁ r₁ (e i) (e j)
      let T_LT₁ := j2RayLTTransition (fun _ => 1) F₁ γ₁ P_LT₁ T₁ e φ₁
      let φ₂_hit := hitTransition F₂' γ₂' T₂' r₂' e
      let U₂ := fun i => canonChart r₂' (e i)
      let O_hit₂ := fun i j => hitOverlap F₂' γ₂' T₂' r₂' (e i) (e j)
      let T_LT₂ := j2RayLTTransition (fun _ => 1) F₂' γ₂' P_LT₂' T₂' e φ₂_hit
      let φ₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
          (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun i j w => φ₁ i.1 j.1 w
      let O_hit₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
          Set (Fin 5 → ℂ) := fun i j =>
        {w | w ∈ U₁' i ∧ w ∈ O_hit₁ i.1 j.1 ∧ φ₁ i.1 j.1 w ∈ U₁' j}
      let T_LT₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
          (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun i j w => T_LT₁ i.1 j.1 w
      IsHitFlowData g₁ F₁ γ₁ ρ₁ r₁ K₁ T₁ ∧
      IsRadialFrameOn g₁ ρ₁ F₁ ∧
      IsHitTransition F₁ γ₁ T₁ r₁ e φ₁ ∧
      (∀ x k : Point, ‖x‖ < r₁ → ‖k‖ < K₁ →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₁)
          (fun t => j6EinsteinLTConn Λ g₁ F₁ (γ₁ x k t) (deriv (γ₁ x k) t)) (fun t => P_LT₁ x k t)) ∧
      J2IsDescendedLTBundleCocycle U₁ O_hit₁ φ₁ T_LT₁ ∧
      IsHitFlowData g₂ F₂' γ₂' ρ₂' r₂' K₂' T₂' ∧
      IsRadialFrameOn g₂ ρ₂' F₂' ∧
      IsHitTransition F₂' γ₂' T₂' r₂' e φ₂_hit ∧
      (∀ x k : Point, ‖x‖ < r₂' → ‖k‖ < K₂' →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂')
          (fun t => j6EinsteinLTConn Λ g₂ F₂' (γ₂' x k t) (deriv (γ₂' x k) t)) (fun t => P_LT₂' x k t)) ∧
      J2IsDescendedLTBundleCocycle U₂ O_hit₂ φ₂_hit T_LT₂ ∧
      0 < r_Q' ∧ r_Q' ≤ r₂' / 5 ∧ ‖comp.affHom.base 0‖ < r_Q' ∧
      S_Q₂' 0 = 1 ∧
      (∀ a b : Fin 2,
        DifferentiableOn ℂ (fun y => (S_Q₂' y).1.val a b) (Metric.ball (0 : Point) r_Q') ∧
        DifferentiableOn ℂ (fun y => (S_Q₂' y).2.val a b) (Metric.ball (0 : Point) r_Q')) ∧
      (∀ y : Point, ‖y‖ < r_Q' →
        φ₂ (ψ₂ y) = y ∧
        FullSpinGroup.vectorMatrix (S_Q₂' y) =
          (F₂' y)⁻¹ *
            (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y))) ∧
      S_Φ 0 = S_Q₂' (comp.affHom.base 0) * comp.spin ∧
      (i3FullSpinMatrix (S_Q₂' (comp.affHom.base 0)))⁻¹ * i3FullSpinMatrix (S_Φ 0) = L ∧
      (∀ a b : Fin 2,
        DifferentiableOn ℂ (fun y => (S_Φ y).1.val a b) (Metric.ball (0 : Point) r₁) ∧
        DifferentiableOn ℂ (fun y => (S_Φ y).2.val a b) (Metric.ball (0 : Point) r₁)) ∧
      (∀ y : Point, ‖y‖ < r₁ →
        ‖comp.affHom.base y‖ < r₂' / 5 ∧
        FullSpinGroup.vectorMatrix (S_Φ y) =
          (F₂' (comp.affHom.base y))⁻¹ *
            ActualNonlinearMetricPullback.jacobian comp.affHom.base y * F₁ y) ∧
      (∀ i, IsOpen (U₁' i) ∧ U₁' i ⊆ U₁ i.1 ∧
        DifferentiableOn ℂ (f_ray i) (U₁' i) ∧ Set.MapsTo (f_ray i) (U₁' i) (U₂ i.2)) ∧
      (∀ (c₁ : Bool × Bool) (z : ℂ × ℂ), ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        ∃ c₂ : Bool × Bool, (![0, 0, 0, z.1, z.2] : Fin 5 → ℂ) ∈ U₁' (c₁, c₂)) ∧
      (∀ i, ∀ w ∈ U₁' i,
        let y₁ := hitBase i.1 w
        let k₁ := canonDir F₁ i.1 w
        let w₂ := f_ray i w
        ∃ (k₂ : Point) (lam s τ : ℂ), lam ≠ 0 ∧ s ≠ 0 ∧ ‖k₂‖ < K₂' ∧ ‖τ‖ < T₂' ∧
          (ActualNonlinearMetricPullback.jacobian comp.affHom.base y₁).mulVec k₁ = lam • k₂ ∧
          (∀ t : ℂ, ‖t‖ < T₁ → ‖lam * t‖ < T₂' ∧
            comp.affHom.base (γ₁ y₁ k₁ t) = γ₂' (comp.affHom.base y₁) k₂ (lam * t)) ∧
          canonHitAt F₂' γ₂' T₂' (comp.affHom.base y₁) k₂ i.2 w₂ s τ ∧
          B i w = P_LT₂' (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁) ∧
          (y₁ = 0 →
            B i w = P_LT₂' (comp.affHom.base 0) k₂ τ *
              i3FullSpinMatrix (S_Q₂' (comp.affHom.base 0)) * L ∧
            (comp.affHom.base 0 = 0 → τ = 0 ∧ B i w = L))) ∧
      (∀ i j, ∀ w ∈ O_hit₁' i j,
        f_ray i w ∈ O_hit₂ i.2 j.2 ∧
        f_ray j (φ₁' i j w) = φ₂_hit i.2 j.2 (f_ray i w)) ∧
      J6MovingBundleComparison U₁' O_hit₁' φ₁' T_LT₁' T_LT₂ Prod.snd f_ray B ∧
      (∀ i, ∀ w ∈ U₁' i,
        j3PullbackTwoForm (B i w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
        j3PushforwardContraTwoForm (B i w) (i3InfinityContra (Λ / 6)) =
          i3InfinityContra (Λ / 6)) := by
  let Φ : Point → Point := comp.affHom.base
  let L := j3InducedLTMatrix comp
  have hΦ0_rQ : ‖Φ 0‖ < r_Q := lt_of_lt_of_le hΦ0_bd (min_le_left _ _)
  rcases j6_curved_nat_source_setup hj6a hj2 h42hit hEin₁ hIso hr₂_pos hr₂_le_R₂ hT₂_pos hrQ_le
      hRad₂ (fun y hy => (hSQ2_all y hy).2) hΦ0_bd with ⟨wSrc, hSrc⟩
  let F₁ := wSrc.1.1
  let γ₁ := wSrc.1.2.1
  let ρ₁_h := wSrc.1.2.2.1.1
  let R₁ := wSrc.1.2.2.1.2.1
  let r₁ := wSrc.1.2.2.1.2.2.1
  let K₁ := wSrc.1.2.2.1.2.2.2.1
  let T₁ := wSrc.1.2.2.1.2.2.2.2
  let P_LT₁ := wSrc.1.2.2.2
  let r_bd := wSrc.2.1.1
  let M_S := wSrc.2.1.2
  let S_Φ := wSrc.2.2
  have hr₁_pos := hSrc.1
  have hr₁_lt_bd := hSrc.2.1
  have hR₁ρ := hSrc.2.2.1
  have hT₁_pos := hSrc.2.2.2.1
  have hT₁_le_T2 := hSrc.2.2.2.2.1
  have hMS_pos := hSrc.2.2.2.2.2.1
  have hg₁_reg := hSrc.2.2.2.2.2.2.1
  have hSrc1 := hSrc.2.2.2.2.2.2.2
  have hHit₁ := hSrc1.1
  have hRad₁ := hSrc1.2.1
  have hTrans₁ := hSrc1.2.2.1
  have hP₁_ode := hSrc1.2.2.2.1
  have hCoc₁ := hSrc1.2.2.2.2.1
  have hSΦ0 : S_Φ 0 = S_Q₂ (Φ 0) * comp.spin := hSrc1.2.2.2.2.2.1
  have hΦ_on_bd := hSrc1.2.2.2.2.2.2.1
  have hγ₁_stay_bd := hSrc1.2.2.2.2.2.2.2
  clear hEin₁ hIso h42hit hSrc hSrc1
  let κ₂ : Bool × Bool → (Fin 5 → ℂ) → Fin 2 → ℂ := fun c₁ w =>
    FullSpinGroup.spinorAction (S_Φ (hitBase c₁ w)).1 (p1Spinor c₁.1 (w 3))
  let π₂ : Bool × Bool → (Fin 5 → ℂ) → Fin 2 → ℂ := fun c₁ w =>
    FullSpinGroup.spinorAction (S_Φ (hitBase c₁ w)).2 (p1Spinor c₁.2 (w 4))
  let ζ₁ : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i w =>
    κ₂ i.1 w (p1Other i.2.1) / κ₂ i.1 w (p1Hat i.2.1)
  let ζ₂ : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i w =>
    π₂ i.1 w (p1Other i.2.2) / π₂ i.1 w (p1Hat i.2.2)
  let lam_fn : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i w =>
    κ₂ i.1 w (p1Hat i.2.1) * π₂ i.1 w (p1Hat i.2.2)
  let k₂_fn : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → Point := fun i w =>
    (F₂ (Φ (hitBase i.1 w))).mulVec (nullDir i.2 (ζ₁ i w, ζ₂ i w))
  let τ₂_fn : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i w =>
    hτ₂ i.2 (Φ (hitBase i.1 w)) (ζ₁ i w, ζ₂ i w)
  let U₁' : (Bool × Bool) × (Bool × Bool) → Set (Fin 5 → ℂ) := fun i =>
    {w | w ∈ canonChart r₁ i.1 ∧
      κ₂ i.1 w (p1Hat i.2.1) ≠ 0 ∧ π₂ i.1 w (p1Hat i.2.2) ≠ 0 ∧
      ‖ζ₁ i w‖ < 5 / 4 ∧ ‖ζ₂ i w‖ < 5 / 4}
  let f_ray : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun i w =>
    hw₂ i.2 (Φ (hitBase i.1 w)) (ζ₁ i w, ζ₂ i w)
  let B : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun i w =>
    P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w) * i3FullSpinMatrix (S_Φ (hitBase i.1 w))
  have hPT := j6_curved_nat_push_and_tau h42uniq hr₁_lt_bd hR₁ρ hT₁_pos hT₁_le_T2 hMS_pos
      hr₂_pos hT₂_pos hT₂_le_T₂h hg₁_reg hHit₁ hHit₂ hRad₂ hτ₂_prop hwh_hits hΦ_on_bd hγ₁_stay_bd
  have hU₁_open := hPT.1
  have hκ₂_diff := hPT.2.1
  have hπ₂_diff := hPT.2.2.1
  have hU₁'_open := hPT.2.2.2.1
  have hPush_alg := hPT.2.2.2.2.1
  have hPush_geo := hPT.2.2.2.2.2.1
  have hτ₂_bd := hPT.2.2.2.2.2.2
  clear h42uniq hR₁ρ hT₁_le_T2 hMS_pos hg₁_reg hτ₂_prop hT₂_le_T₂h hPT
  let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
  let φ₁ := hitTransition F₁ γ₁ T₁ r₁ e
  let φ₂_hit := hitTransition F₂ γ₂ T₂ r₂ e
  let O_hit₁ := fun i j => hitOverlap F₁ γ₁ T₁ r₁ i j
  let O_hit₂ := fun i j => hitOverlap F₂ γ₂ T₂ r₂ i j
  let T_LT₁ := j2RayLTTransition (fun _ => 1) F₁ γ₁ P_LT₁ T₁ e φ₁
  let T_LT₂ := j2RayLTTransition (fun _ => 1) F₂ γ₂ P_LT₂ T₂ e φ₂_hit
  let O_hit₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) → Set (Fin 5 → ℂ) :=
    fun i j => {w | w ∈ U₁' i ∧ w ∈ O_hit₁ i.1 j.1 ∧ φ₁ i.1 j.1 w ∈ U₁' j}
  have hOv_and_Coc : ∀ i j, ∀ w ∈ O_hit₁' i j,
      f_ray i w ∈ O_hit₂ i.2 j.2 ∧
      f_ray j (φ₁ i.1 j.1 w) = φ₂_hit i.2 j.2 (f_ray i w) ∧
      T_LT₂ i.2 j.2 (f_ray i w) * B i w = B j (φ₁ i.1 j.1 w) * T_LT₁ i.1 j.1 w := by
    intro i j w ⟨hwUi, hwOv, hw'Uj⟩
    have hΦy₁ := hΦ_on_bd (hitBase i.1 w) (hwUi.1.1.trans hr₁_lt_bd)
    have hΦy₁' := hΦ_on_bd (hitBase j.1 (φ₁ i.1 j.1 w)) (hw'Uj.1.1.trans hr₁_lt_bd)
    rcases hPush_alg i w hwUi with ⟨hlam_ne, _, hk₂_K, _⟩
    rcases hPush_alg j (φ₁ i.1 j.1 w) hw'Uj with ⟨_, _, hk₂'_K, hJF₁k₁'⟩
    have hτ₁_info := hτ₂_bd i w hwUi
    have hτ₂_info := hτ₂_bd j (φ₁ i.1 j.1 w) hw'Uj
    have hhit21 := hwh_hits (Φ (hitBase i.1 w)) i.2 (ζ₁ i w, ζ₂ i w) hΦy₁.2.1 hwUi.2.2.2.1 hwUi.2.2.2.2
    have hhit22 := hwh_hits (Φ (hitBase j.1 (φ₁ i.1 j.1 w))) j.2
      (ζ₁ j (φ₁ i.1 j.1 w), ζ₂ j (φ₁ i.1 j.1 w)) hΦy₁'.2.1 hw'Uj.2.2.2.1 hw'Uj.2.2.2.2
    have hk₁_K₁ : ‖canonDir F₁ i.1 w‖ < K₁ :=
      j6_hit_kbound hHit₁ i.1 (hitBase i.1 w) (hitDir w) hwUi.1.1 hwUi.1.2.1 hwUi.1.2.2
    exact j6_curved_nat_overlap_cocycle hj6a hj2 hi3a h42rep hT₁_pos hT₂_pos
      hHit₁ hRad₁ hTrans₁ hP₁_ode
      hHit₂ hRad₂ hTrans₂ (fun x k hx hk => (hP₂_ode x k hx hk).1) hRep₂
      hwUi.1 hwOv hlam_ne hk₂_K hτ₁_info.1 hτ₁_info.2.1
      hΦy₁.2.1 hτ₁_info.2.2.2.2.1 hhit21
      hΦy₁'.2.1 hΦy₁'.2.2.2.2.1 hJF₁k₁' hk₂'_K hτ₂_info.1 hτ₂_info.2.2.2.2.1 hhit22
      (hPush_geo i w hwUi)
      (fun t ht => by
        rcases hΦ_on_bd _ (hγ₁_stay_bd _ _ t hwUi.1.1 hk₁_K₁ ht) with
          ⟨h1, _, _, h4, h5, h6, h7, h8⟩
        exact ⟨h1, h4, h5, h6, fun a b => ⟨(h8 a b).1, (h8 a b).2.1⟩, h7⟩)
  have hζ_diff : ∀ i, ∀ w ∈ U₁' i, DifferentiableAt ℂ (ζ₁ i) w ∧ DifferentiableAt ℂ (ζ₂ i) w := by
    intro i w hw
    refine ⟨?_, ?_⟩
    · have hEq : ζ₁ i = fun u => κ₂ i.1 u (p1Other i.2.1) * (κ₂ i.1 u (p1Hat i.2.1))⁻¹ := by
        funext u; exact div_eq_mul_inv _ _
      rw [hEq]
      have hnum : DifferentiableAt ℂ (fun u => κ₂ i.1 u (p1Other i.2.1)) w :=
        (hκ₂_diff i.1 (p1Other i.2.1) w hw.1).differentiableAt ((hU₁_open i.1).mem_nhds hw.1)
      have hden : DifferentiableAt ℂ (fun u => κ₂ i.1 u (p1Hat i.2.1)) w :=
        (hκ₂_diff i.1 (p1Hat i.2.1) w hw.1).differentiableAt ((hU₁_open i.1).mem_nhds hw.1)
      have hden_inv : DifferentiableAt ℂ (fun u => (κ₂ i.1 u (p1Hat i.2.1))⁻¹) w :=
        hden.inv hw.2.1
      exact hnum.mul hden_inv
    · have hEq : ζ₂ i = fun u => π₂ i.1 u (p1Other i.2.2) * (π₂ i.1 u (p1Hat i.2.2))⁻¹ := by
        funext u; exact div_eq_mul_inv _ _
      rw [hEq]
      have hnum : DifferentiableAt ℂ (fun u => π₂ i.1 u (p1Other i.2.2)) w :=
        (hπ₂_diff i.1 (p1Other i.2.2) w hw.1).differentiableAt ((hU₁_open i.1).mem_nhds hw.1)
      have hden : DifferentiableAt ℂ (fun u => π₂ i.1 u (p1Hat i.2.2)) w :=
        (hπ₂_diff i.1 (p1Hat i.2.2) w hw.1).differentiableAt ((hU₁_open i.1).mem_nhds hw.1)
      have hden_inv : DifferentiableAt ℂ (fun u => (π₂ i.1 u (p1Hat i.2.2))⁻¹) w :=
        hden.inv hw.2.2.1
      exact hnum.mul hden_inv
  have hArg_diff : ∀ i, DifferentiableOn ℂ (fun w : Fin 5 → ℂ => (Φ (hitBase i.1 w), (ζ₁ i w, ζ₂ i w))) (U₁' i) := by
    intro i w hw
    have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
    have h1 : DifferentiableAt ℂ (fun u => Φ (hitBase i.1 u)) w :=
      hΦy.2.2.2.2.1.differentiableAt.comp w (j6_hitBase_differentiable i.1 w)
    exact (h1.prodMk ((hζ_diff i w hw).1.prodMk (hζ_diff i w hw).2)).differentiableWithinAt
  have hArg_maps : ∀ i, Set.MapsTo (fun w : Fin 5 → ℂ => (Φ (hitBase i.1 w), (ζ₁ i w, ζ₂ i w))) (U₁' i)
      {q | ‖q.1‖ < R₂ / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} := fun i w hw => by
    have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
    exact ⟨by linarith only [hΦy.2.1, hr₂_le_R₂], hw.2.2.2.1, hw.2.2.2.2⟩
  have hP₂_det_U : ∀ i, ∀ w ∈ U₁' i, (P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w)).det = 1 := by
    intro i w hw
    have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
    have hΦy_r2 : ‖Φ (hitBase i.1 w)‖ < r₂ := j6_lt_of_lt_div_five hr₂_pos hΦy.2.1
    have hhit := hwh_hits (Φ (hitBase i.1 w)) i.2 (ζ₁ i w, ζ₂ i w) hΦy.2.1 hw.2.2.2.1 hw.2.2.2.2
    exact (hj2.1.2.1 (Metric.ball (0 : ℂ) T₂) _ _ Metric.isOpen_ball (convex_ball 0 T₂)
      (hP₂_ode (Φ (hitBase i.1 w)) (k₂_fn i w) hΦy_r2 (hPush_alg i w hw).2.2.1).1
      (fun s hs => (hj6a.2.1 Λ g₂ F₂ R₂ (γ₂ (Φ (hitBase i.1 w)) (k₂_fn i w) s)
        (j6_hit_stay hHit₂ _ _ s hΦy_r2 (hPush_alg i w hw).2.2.1
          (by simpa only [Metric.mem_ball, dist_zero_right] using hs))
        (j6_hit_reg hHit₂) hRad₂ _).2.2.2.2)).1
      (τ₂_fn i w) (by simpa only [Metric.mem_ball, dist_zero_right] using hhit.2.2.1) |>.1
  -- Assemble all conjuncts of the curved bundle naturality block!
  refine ⟨F₁, γ₁, R₁, r₁, K₁, T₁, P_LT₁, F₂, γ₂, R₂, r₂, K₂, T₂, P_LT₂, U₁', f_ray, B, r_Q, S_Φ, S_Q₂,
    hHit₁, hRad₁, hTrans₁, hP₁_ode, hCoc₁,
    hHit₂, hRad₂, hTrans₂, fun x k hx hk => (hP₂_ode x k hx hk).1, hCoc₂,
    hrQ_pos, hrQ_le, hΦ0_rQ, hSQ2_0, hSQ2_diff, hSQ2_all, hSΦ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 15. (i3FullSpinMatrix (S_Q₂ (Φ 0)))⁻¹ * i3FullSpinMatrix (S_Φ 0) = L
  · rw [hSΦ0, j6_i3a_mul hi3a]
    have hinv : (i3FullSpinMatrix (S_Q₂ (Φ 0)))⁻¹ = i3FullSpinMatrix (S_Q₂ (Φ 0))⁻¹ := by
      apply Matrix.inv_eq_right_inv; exact (j6_i3a_inv_det hi3a _).1
    rw [hinv, ← Matrix.mul_assoc, (j6_i3a_inv_det hi3a _).2.1, Matrix.one_mul]
    rfl
  -- 16. DifferentiableOn of S_Φ on ball 0 r₁
  · intro a b
    exact ⟨fun y hy => ((hΦ_on_bd y ((by simpa only [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < r₁).trans hr₁_lt_bd)).2.2.2.2.2.2.2 a b).1.differentiableAt.differentiableWithinAt,
      fun y hy => ((hΦ_on_bd y ((by simpa only [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < r₁).trans hr₁_lt_bd)).2.2.2.2.2.2.2 a b).2.1.differentiableAt.differentiableWithinAt⟩
  -- 17. ∀ y, ‖y‖ < r₁ → ‖Φ y‖ < r₂ / 5 ∧ vectorMatrix (S_Φ y) = (F₂ (Φ y))⁻¹ * J Φ y * F₁ y
  · intro y hy
    have h := hΦ_on_bd y (hy.trans hr₁_lt_bd)
    exact ⟨h.2.1, h.2.2.2.2.2.2.1⟩
  -- 18. ∀ i, IsOpen (U₁' i) ∧ U₁' i ⊆ U₁ i.1 ∧ DifferentiableOn ℂ (f_ray i) (U₁' i) ∧ Set.MapsTo (f_ray i) (U₁' i) (U₂ i.2)
  · intro i
    refine ⟨hU₁'_open i, fun _ hw => hw.1, ?_, fun w hw => ?_⟩
    · have h1 : DifferentiableOn ℂ
          (Prod.fst ∘ fun q : Point × (ℂ × ℂ) => (hw₂ i.2 q.1 q.2, hs₂ i.2 q.1 q.2, hτ₂ i.2 q.1 q.2))
          {q | ‖q.1‖ < R₂ / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} :=
        differentiableOn_fst.comp (hwh_diff i.2) (fun _ _ => Set.mem_univ _)
      exact h1.comp (hArg_diff i) (hArg_maps i)
    · have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
      exact (hwh_hits (Φ (hitBase i.1 w)) i.2 (ζ₁ i w, ζ₂ i w) hΦy.2.1 hw.2.2.2.1 hw.2.2.2.2).1
  -- 19. Covering Q₁(0)
  · intro c₁ z hz1 hz2
    let w : Fin 5 → ℂ := ![0, 0, 0, z.1, z.2]
    have hhb : hitBase c₁ w = 0 := by
      funext p; unfold hitBase; split_ifs <;> simp [w]
    have hwc : w ∈ canonChart r₁ c₁ := by
      refine ⟨by simpa [hhb] using hr₁_pos, ?_, ?_⟩
      · simpa [w] using hz1.trans (by norm_num)
      · simpa [w] using hz2.trans (by norm_num)
    have hκ_ne0 : κ₂ c₁ w ≠ 0 := by
      intro h0
      have h1 := (FullSpinGroup.spinorAction (S_Φ 0).1).injective (by simpa [κ₂, hhb] using h0)
      have h2 := congrFun h1 (p1Hat c₁.1); simp [p1Spinor] at h2
    have hπ_ne0 : π₂ c₁ w ≠ 0 := by
      intro h0
      have h1 := (FullSpinGroup.spinorAction (S_Φ 0).2).injective (by simpa [π₂, hhb] using h0)
      have h2 := congrFun h1 (p1Hat c₁.2); simp [p1Spinor] at h2
    have hpick : ∀ u : Fin 2 → ℂ, u ≠ 0 → ∃ a : Bool, u (p1Hat a) ≠ 0 ∧ ‖u (p1Other a) / u (p1Hat a)‖ < 5 / 4 := by
      intro u hu
      by_cases hlt : ‖u 0‖ < ‖u 1‖
      · refine ⟨true, ?_, ?_⟩
        · simp [p1Hat]; intro h1; rw [h1, norm_zero] at hlt; linarith only [hlt, norm_nonneg (u 0)]
        · simp only [p1Other, p1Hat, ↓reduceIte, norm_div]
          have hpos : 0 < ‖u 1‖ := lt_of_le_of_lt (norm_nonneg _) hlt
          rw [div_lt_iff₀ hpos]; linarith only [hlt, hpos]
      · push Not at hlt
        refine ⟨false, ?_, ?_⟩
        · simp [p1Hat]; intro h0; rw [h0, norm_zero] at hlt
          have h1 : u 1 = 0 := norm_eq_zero.mp (le_antisymm hlt (norm_nonneg _))
          exact hu (funext fun k => by fin_cases k <;> assumption)
        · simp only [p1Other, p1Hat, Bool.false_eq_true, ↓reduceIte, norm_div]
          have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr fun h0 => by
            rw [h0, norm_zero] at hlt
            have h1 : u 1 = 0 := norm_eq_zero.mp (le_antisymm hlt (norm_nonneg _))
            exact hu (funext fun k => by fin_cases k <;> assumption)
          rw [div_lt_iff₀ hpos]; linarith only [hlt, hpos]
    obtain ⟨a₂, ha₂_ne, ha₂_lt⟩ := hpick (κ₂ c₁ w) hκ_ne0
    obtain ⟨b₂, hb₂_ne, hb₂_lt⟩ := hpick (π₂ c₁ w) hπ_ne0
    exact ⟨(a₂, b₂), hwc, ha₂_ne, hb₂_ne, ha₂_lt, hb₂_lt⟩
  -- 20. Null-geodesic pushforward, canonHitAt, & unified B formula on all U₁' i
  · intro i w hw
    rcases hPush_alg i w hw with ⟨hlam_ne, _, hk₂_K, hmul⟩
    have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
    have hhit := hwh_hits (Φ (hitBase i.1 w)) i.2 (ζ₁ i w, ζ₂ i w) hΦy.2.1 hw.2.2.2.1 hw.2.2.2.2
    refine ⟨k₂_fn i w, lam_fn i w, hs₂ i.2 (Φ (hitBase i.1 w)) (ζ₁ i w, ζ₂ i w), τ₂_fn i w,
      hlam_ne, hhit.2.1, hk₂_K, hhit.2.2.1, hmul,
      fun t ht => ⟨(hPush_geo i w hw t ht).2.1, (hPush_geo i w hw t ht).2.2⟩,
      hhit.2.2, rfl, fun hhb0 => ?_⟩
    have hBeq : B i w = P_LT₂ (Φ 0) (k₂_fn i w) (τ₂_fn i w) * i3FullSpinMatrix (S_Q₂ (Φ 0)) * L := by
      simp only [B, hhb0, hSΦ0, j6_i3a_mul hi3a, Matrix.mul_assoc]; rfl
    refine ⟨hBeq, fun hΦ0_eq => ?_⟩
    have hτ0 : τ₂_fn i w = 0 := (hτ₂_bd i w hw).2.2.2.2.2 (by rw [hhb0]; exact hΦ0_eq)
    have hP0 : P_LT₂ 0 (k₂_fn i w) 0 = 1 :=
      (hP₂_ode 0 (k₂_fn i w) (by simpa only [norm_zero] using hr₂_pos) hk₂_K).1.2.1
    have hΦ0_eq' : Φ 0 = 0 := hΦ0_eq
    exact ⟨hτ0, by rw [hBeq, hτ0, hΦ0_eq', hP0, hSQ2_0, j6_i3a_one hi3a, Matrix.one_mul, Matrix.one_mul]⟩
  -- 21. Overlap compatibility of f_ray
  · intro i j w hw
    exact ⟨(hOv_and_Coc i j w hw).1, (hOv_and_Coc i j w hw).2.1⟩
  -- 22. J6MovingBundleComparison
  · refine ⟨?_, ?_, fun i j w hw => (hOv_and_Coc i j w hw).2.2.symm⟩
    · intro i a b
      have hτ₂_diff : DifferentiableOn ℂ (τ₂_fn i) (U₁' i) := by
        have h1 : DifferentiableOn ℂ
            ((Prod.snd ∘ Prod.snd) ∘ fun q : Point × (ℂ × ℂ) => (hw₂ i.2 q.1 q.2, hs₂ i.2 q.1 q.2, hτ₂ i.2 q.1 q.2))
            {q | ‖q.1‖ < R₂ / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} :=
          (differentiableOn_snd.comp differentiableOn_snd (fun _ _ => Set.mem_univ _)).comp
            (hwh_diff i.2) (fun _ _ => Set.mem_univ _)
        exact h1.comp (hArg_diff i) (hArg_maps i)
      have hk₂_diff : DifferentiableOn ℂ (k₂_fn i) (U₁' i) := by
        intro w hw
        have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
        have h1 : DifferentiableAt ℂ (fun u => Φ (hitBase i.1 u)) w :=
          hΦy.2.2.2.2.1.differentiableAt.comp w (j6_hitBase_differentiable i.1 w)
        have hζ₁_d : DifferentiableAt ℂ (ζ₁ i) w := (hζ_diff i w hw).1
        have hζ₂_d : DifferentiableAt ℂ (ζ₂ i) w := (hζ_diff i w hw).2
        have hnd_d : ∀ q : Index, DifferentiableAt ℂ (fun u => nullDir i.2 (ζ₁ i u, ζ₂ i u) q) w := fun q => by
          have ha : DifferentiableAt ℂ (fun u => p1Spinor i.2.1 (ζ₁ i u) q.1) w := by
            unfold p1Spinor; split_ifs; exact differentiableAt_const _; exact hζ₁_d
          have hb : DifferentiableAt ℂ (fun u => p1Spinor i.2.2 (ζ₂ i u) q.2) w := by
            unfold p1Spinor; split_ifs; exact differentiableAt_const _; exact hζ₂_d
          exact ha.mul hb
        rw [differentiableWithinAt_pi]
        intro p
        have hsum : DifferentiableAt ℂ (fun u => ∑ q : Index, F₂ (Φ (hitBase i.1 u)) p q *
            nullDir i.2 (ζ₁ i u, ζ₂ i u) q) w :=
          DifferentiableAt.fun_sum fun q _ =>
            (((hRad₂.2 (Φ (hitBase i.1 w)) (by simpa only [Metric.mem_ball, dist_zero_right] using hΦy.2.2.2.1)).1 p q).differentiableAt.comp w h1).mul
              (hnd_d q)
        exact hsum.differentiableWithinAt
      have hΦ_diff : DifferentiableOn ℂ (fun w : Fin 5 → ℂ => Φ (hitBase i.1 w)) (U₁' i) :=
        fun w hw => ((hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)).2.2.2.2.1.differentiableAt.comp w
          (j6_hitBase_differentiable i.1 w)).differentiableWithinAt
      have hFlow : DifferentiableOn ℂ (fun w : Fin 5 → ℂ => (Φ (hitBase i.1 w), k₂_fn i w, τ₂_fn i w)) (U₁' i) :=
        hΦ_diff.prodMk (hk₂_diff.prodMk hτ₂_diff)
      have hFlow_maps : Set.MapsTo (fun w : Fin 5 → ℂ => (Φ (hitBase i.1 w), k₂_fn i w, τ₂_fn i w))
          (U₁' i) (flowDom r₂ K₂ T₂) := fun w hw => by
        have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
        have hhit := hwh_hits (Φ (hitBase i.1 w)) i.2 (ζ₁ i w, ζ₂ i w) hΦy.2.1 hw.2.2.2.1 hw.2.2.2.2
        exact ⟨j6_lt_of_lt_div_five hr₂_pos hΦy.2.1, (hPush_alg i w hw).2.2.1, hhit.2.2.1⟩
      have hS_spin_diff : ∀ p q : Fin 4, DifferentiableOn ℂ (fun w => i3FullSpinMatrix (S_Φ (hitBase i.1 w)) p q) (U₁' i) := by
        intro p q w hw
        have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
        exact (j6_diffAt_fullSpinMatrix
          (fun r s => (hΦy.2.2.2.2.2.2.2 r s).1.differentiableAt.comp w (j6_hitBase_differentiable i.1 w))
          (fun r s => (hΦy.2.2.2.2.2.2.2 r s).2.1.differentiableAt.comp w (j6_hitBase_differentiable i.1 w))
          p q).differentiableWithinAt
      have hB_eq : (fun w => B i w a b) = fun w => ∑ k : Fin 4,
          P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w) a k * i3FullSpinMatrix (S_Φ (hitBase i.1 w)) k b := by
        funext w; simp [B, Matrix.mul_apply]
      rw [hB_eq]
      exact DifferentiableOn.fun_sum fun k _ => ((hP₂_diff a k).comp hFlow hFlow_maps).mul (hS_spin_diff k b)
    · intro i w hw
      simp only [B, Matrix.det_mul, hP₂_det_U i w hw, (j6_i3a_inv_det hi3a (S_Φ (hitBase i.1 w))).2.2, mul_one]
  -- 23. Infinity-pair invariance of B i w
  · intro i w hw
    have hΦy := hΦ_on_bd (hitBase i.1 w) (hw.1.1.trans hr₁_lt_bd)
    have hhit := hwh_hits (Φ (hitBase i.1 w)) i.2 (ζ₁ i w, ζ₂ i w) hΦy.2.1 hw.2.2.2.1 hw.2.2.2.2
    have hP_inf := (hP₂_ode (Φ (hitBase i.1 w)) (k₂_fn i w) (j6_lt_of_lt_div_five hr₂_pos hΦy.2.1)
      (hPush_alg i w hw).2.2.1).2 (τ₂_fn i w) hhit.2.2.1
    have hS_inf := j6_i3a_inf hi3a (S_Φ (hitBase i.1 w)) (Λ / 6)
    have hS_inv : (i3FullSpinMatrix (S_Φ (hitBase i.1 w)))⁻¹ = i3FullSpinMatrix (S_Φ (hitBase i.1 w))⁻¹ := by
      apply Matrix.inv_eq_right_inv; exact (j6_i3a_inv_det hi3a _).1
    have hB_inv : (B i w)⁻¹ = (i3FullSpinMatrix (S_Φ (hitBase i.1 w)))⁻¹ *
        (P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w))⁻¹ := by
      apply Matrix.inv_eq_right_inv
      simp only [B, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (i3FullSpinMatrix _), Matrix.mul_nonsing_inv _
        (by rw [(j6_i3a_inv_det hi3a _).2.2]; exact isUnit_one), Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (by rw [hP₂_det_U i w hw]; exact isUnit_one)]
    refine ⟨?_, ?_⟩
    · unfold j3PullbackTwoForm
      rw [hB_inv, Matrix.transpose_mul]
      calc ((P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w))⁻¹).transpose *
              ((i3FullSpinMatrix (S_Φ (hitBase i.1 w)))⁻¹).transpose *
              i3InfinityCov (Λ / 6) *
              ((i3FullSpinMatrix (S_Φ (hitBase i.1 w)))⁻¹ *
                (P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w))⁻¹)
          = ((P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w))⁻¹).transpose *
              (((i3FullSpinMatrix (S_Φ (hitBase i.1 w))⁻¹).transpose * i3InfinityCov (Λ / 6) *
                i3FullSpinMatrix (S_Φ (hitBase i.1 w))⁻¹)) *
              (P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w))⁻¹ := by
            rw [hS_inv]; simp only [Matrix.mul_assoc]
        _ = i3InfinityCov (Λ / 6) := by rw [hS_inf.1]; exact hP_inf.1
    · unfold j3PushforwardContraTwoForm
      simp only [B, Matrix.transpose_mul]
      calc P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w) * i3FullSpinMatrix (S_Φ (hitBase i.1 w)) *
              i3InfinityContra (Λ / 6) *
              ((i3FullSpinMatrix (S_Φ (hitBase i.1 w))).transpose *
                (P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w)).transpose)
          = P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w) *
              (i3FullSpinMatrix (S_Φ (hitBase i.1 w)) * i3InfinityContra (Λ / 6) *
                (i3FullSpinMatrix (S_Φ (hitBase i.1 w))).transpose) *
              (P_LT₂ (Φ (hitBase i.1 w)) (k₂_fn i w) (τ₂_fn i w)).transpose := by
            simp only [Matrix.mul_assoc]
        _ = i3InfinityContra (Λ / 6) := by rw [hS_inf.2]; exact hP_inf.2

private theorem j6_einstein_of_recovers
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {g : MetricField}
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (hRec : CalibratedAffineRecovers (opToCalibratedAffine O) g) :
    IsMarkedEinsteinGerm Λ g := by
  have hC : IsCalibratedAffineObject Λ (opToCalibratedAffine O) := (hi3b.1.1 Λ ι O hO).1.2
  rcases hi3b.1.2.2.1 Λ ι (opToCalibratedAffine O) hC with ⟨g₀, hg₀⟩
  exact j6_markedEinstein_congr hg₀.2.2.1 (hg₀.2.1 g hRec).symm


private theorem j6_part3a_nat_square
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h57eq : T_5_7_calibrated_affine_equivalence_v1)
    (hh4affcomp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    {Λ : ℂ} {κ κ' : Type} [Fintype κ']
    {O₂ : IndependentOperatorTuple κ} {S₂ : RayTuple κ'} {g₂ : MetricField}
    (hO₂ : IsIndependentOperatorObjectV2 Λ O₂)
    (hRec₂ : CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂)
    (hS₂ : IsRayObjectT Λ S₂) (hRay₂ : RayRecoversT S₂ g₂)
    {hN₂ : MetricField} {ρ₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) :
    ∃ ρ_sq : ℝ, 0 < ρ_sq ∧
      ∀ {ι : Type} (O₁ : IndependentOperatorTuple ι) (g₁ : MetricField),
        IsIndependentOperatorObjectV2 Λ O₁ →
        CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ →
        ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ_sq →
          ∀ (comp : OpPhysicalComparison ι κ),
            IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁)
              (opToCalibratedAffine O₂) ρ' E₂ φ₂ ψ₂ comp.affHom comp.spin →
            IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ comp.affHom.base comp.spin →
            let C_O₁ := opToCalibratedAffine O₁
            let C_O₂ := opToCalibratedAffine O₂
            ∃ (κ_can₁ : Type) (_ : Fintype κ_can₁) (n_can₁ : ℕ)
              (S_can₁ : RayTuple κ_can₁) (C_can₁ : CalibratedAffineTuple κ_can₁)
              (Q_can₁ : IndependentOperatorTuple (Fin n_can₁))
              (h_can_to₁ : CalibratedAffineHom κ_can₁ (Fin n_can₁))
              (h_can_from₁ : CalibratedAffineHom (Fin n_can₁) κ_can₁)
              (κ_can₂ : Type) (_ : Fintype κ_can₂) (n_can₂ : ℕ)
              (S_can₂ : RayTuple κ_can₂) (C_can₂ : CalibratedAffineTuple κ_can₂)
              (Q_can₂ : IndependentOperatorTuple (Fin n_can₂))
              (h_can_to₂ : CalibratedAffineHom κ_can₂ (Fin n_can₂))
              (h_can_from₂ : CalibratedAffineHom (Fin n_can₂) κ_can₂)
              (h_beta₁ : CalibratedAffineHom ι (Fin n_can₁))
              (h_betaInv₁ : CalibratedAffineHom (Fin n_can₁) ι)
              (h_beta₂ : CalibratedAffineHom κ (Fin n_can₂))
              (h_betaInv₂ : CalibratedAffineHom (Fin n_can₂) κ)
              (h_CanRf : CalibratedAffineHom (Fin n_can₁) (Fin n_can₂)),
              let C_Qcan₁ := opToCalibratedAffine Q_can₁
              let C_Qcan₂ := opToCalibratedAffine Q_can₂
              J6CanonicalModel Λ g₁ S_can₁ C_can₁ Q_can₁ h_can_to₁ h_can_from₁ ∧
              J6CanonicalModel Λ g₂ S_can₂ C_can₂ Q_can₂ h_can_to₂ h_can_from₂ ∧
              IsCalibratedAffineComparison C_O₁ C_Qcan₁ h_beta₁ ∧ h_beta₁.base = id ∧
              IsCalibratedAffineComparison C_Qcan₁ C_O₁ h_betaInv₁ ∧ h_betaInv₁.base = id ∧
              CalibratedAffineComparisonGermEq C_O₁ C_O₁
                (h4CompAffHom C_Qcan₁ h_beta₁ h_betaInv₁) (idCalibratedAffineHom C_O₁) ∧
              CalibratedAffineComparisonGermEq C_Qcan₁ C_Qcan₁
                (h4CompAffHom C_O₁ h_betaInv₁ h_beta₁) (idCalibratedAffineHom C_Qcan₁) ∧
              IsCalibratedAffineComparison C_O₂ C_Qcan₂ h_beta₂ ∧ h_beta₂.base = id ∧
              IsCalibratedAffineComparison C_Qcan₂ C_O₂ h_betaInv₂ ∧ h_betaInv₂.base = id ∧
              CalibratedAffineComparisonGermEq C_O₂ C_O₂
                (h4CompAffHom C_Qcan₂ h_beta₂ h_betaInv₂) (idCalibratedAffineHom C_O₂) ∧
              CalibratedAffineComparisonGermEq C_Qcan₂ C_Qcan₂
                (h4CompAffHom C_O₂ h_betaInv₂ h_beta₂) (idCalibratedAffineHom C_Qcan₂) ∧
              IsCalibratedAffinePhysicalArrow C_Qcan₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂ h_CanRf comp.spin ∧
              h_CanRf.base =ᶠ[𝓝 (0 : MPt)] comp.affHom.base ∧
              IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂
                (h4CompAffHom C_O₂ comp.affHom h_beta₂) comp.spin ∧
              IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂
                (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf) comp.spin ∧
              CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
                (h4CompAffHom C_O₂ comp.affHom h_beta₂, comp.spin)
                (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf, comp.spin) := by
  have hC₂ : IsCalibratedAffineObject Λ (opToCalibratedAffine O₂) := (hi3b.1.1 Λ κ O₂ hO₂).1.2
  have hEin₂ : IsMarkedEinsteinGerm Λ g₂ := j6_einstein_of_recovers hi3b hO₂ hRec₂
  rcases hj6a.2.2.2.2.2 Λ κ O₂ g₂ hO₂ hRec₂ hEin₂ with
    ⟨κ_can₂, hfin₂, n_can₂, S_can₂, C_can₂, Q_can₂, h_can_to₂, h_can_from₂, h_beta₂, h_betaInv₂, hCan2p⟩
  have hCanModel₂ := hCan2p.1
  have hBeta₂Cmp := hCan2p.2.1
  have hBeta₂Base := hCan2p.2.2.1
  have hBetaInv₂Cmp := hCan2p.2.2.2.1
  have hBetaInv₂Base := hCan2p.2.2.2.2.1
  have hVeq₂ := hCan2p.2.2.2.2.2.1
  have hBeta₂Rt1 := hCan2p.2.2.2.2.2.2.1
  have hBeta₂Rt2 := hCan2p.2.2.2.2.2.2.2
  have hQcan₂ : IsIndependentOperatorObjectV2 Λ Q_can₂ := hCanModel₂.2.2.2.2.2.2.1
  have hCQcan₂ : IsCalibratedAffineObject Λ (opToCalibratedAffine Q_can₂) :=
    (hi3b.1.1 Λ (Fin n_can₂) Q_can₂ hQcan₂).1.2
  have hRecQcan₂ : CalibratedAffineRecovers (opToCalibratedAffine Q_can₂) g₂ :=
    hCanModel₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  rcases j6_fixed_comp_pullback hBeta₂Cmp hBeta₂Base hBetaInv₂Cmp hBetaInv₂Base hVeq₂ with ⟨W₂, hW₂p⟩
  have hW₂_open := hW₂p.1
  have h0W₂ := hW₂p.2.1
  have hPb₂ := hW₂p.2.2
  have hφ₂_an : AnalyticAt ℂ φ₂ 0 := hAdm.1.2.2.1
  have hφ₂_0 : φ₂ 0 = 0 := hAdm.1.2.2.2.1
  have hφ₂_pre : φ₂ ⁻¹' W₂ ∈ 𝓝 (0 : Point) :=
    hφ₂_an.continuousAt.preimage_mem_nhds (by rw [hφ₂_0]; exact hW₂_open.mem_nhds h0W₂)
  rcases Metric.mem_nhds_iff.mp hφ₂_pre with ⟨ρ_W, hρW_pos, hρW_sub⟩
  rcases h57eq.2.1.2 Λ κ κ' ‹Fintype κ'› (opToCalibratedAffine O₂) S₂ g₂ hC₂ hRec₂ hS₂ hRay₂
      hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm with ⟨ρ_O2, hO2p⟩
  have hρO2_pos := hO2p.1
  have hPbAdm_O2 := hO2p.2.2.1
  rcases h57eq.2.1.2 Λ (Fin n_can₂) κ' ‹Fintype κ'› (opToCalibratedAffine Q_can₂) S₂ g₂ hCQcan₂ hRecQcan₂
      hS₂ hRay₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm with ⟨ρ_Q2, hQ2p⟩
  have hρQ2_pos := hQ2p.1
  have hPbAdm_Q2 := hQ2p.2.2.1
  have hEquiv_Q2 := hQ2p.2.2.2.1
  let ρ_sq : ℝ := min ρ_O2 (min ρ_Q2 ρ_W)
  have hρsq_pos : 0 < ρ_sq := lt_min hρO2_pos (lt_min hρQ2_pos hρW_pos)
  have hρsq_le_O2 : ρ_sq ≤ ρ_O2 := min_le_left _ _
  have hρsq_le_Q2 : ρ_sq ≤ ρ_Q2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρsq_le_W : ρ_sq ≤ ρ_W := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ_sq, hρsq_pos, ?_⟩
  intro ι O₁ g₁ hO₁ hRec₁ ρ' hρ'_pos hρ'_le comp hArr hIso
  have hC₁ : IsCalibratedAffineObject Λ (opToCalibratedAffine O₁) := (hi3b.1.1 Λ ι O₁ hO₁).1.2
  have hEin₁ : IsMarkedEinsteinGerm Λ g₁ := j6_einstein_of_recovers hi3b hO₁ hRec₁
  rcases hj6a.2.2.2.2.2 Λ ι O₁ g₁ hO₁ hRec₁ hEin₁ with
    ⟨κ_can₁, hfin₁, n_can₁, S_can₁, C_can₁, Q_can₁, h_can_to₁, h_can_from₁, h_beta₁, h_betaInv₁, hCan1p⟩
  have hCanModel₁ := hCan1p.1
  have hBeta₁Cmp := hCan1p.2.1
  have hBeta₁Base := hCan1p.2.2.1
  have hBetaInv₁Cmp := hCan1p.2.2.2.1
  have hBetaInv₁Base := hCan1p.2.2.2.2.1
  have hBeta₁Rt1 := hCan1p.2.2.2.2.2.2.1
  have hBeta₁Rt2 := hCan1p.2.2.2.2.2.2.2
  have hRayObj₁ : IsRayObjectT Λ S_can₁ := hCanModel₁.1
  have hRayRec₁ : RayRecoversT S_can₁ g₁ := hCanModel₁.2.1
  have hQcan₁ : IsIndependentOperatorObjectV2 Λ Q_can₁ := hCanModel₁.2.2.2.2.2.2.1
  have hCQcan₁ : IsCalibratedAffineObject Λ (opToCalibratedAffine Q_can₁) :=
    (hi3b.1.1 Λ (Fin n_can₁) Q_can₁ hQcan₁).1.2
  have hRecQcan₁ : CalibratedAffineRecovers (opToCalibratedAffine Q_can₁) g₁ :=
    hCanModel₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1
  have hEqQ1Q2 := hEquiv_Q2 (Fin n_can₁) κ_can₁ hfin₁ (opToCalibratedAffine Q_can₁) S_can₁ g₁
    hCQcan₁ hRecQcan₁ hRayObj₁ hRayRec₁ ρ' hρ'_pos (hρ'_le.trans hρsq_le_Q2)
  have hArrToIsoQ := hEqQ1Q2.1
  rcases hEqQ1Q2.2.2 with ⟨eSrcMet, _, _, eSrcCalAff, _, _, _, hBijs⟩
  have hMetInv := hBijs.1
  have hCalInv := hBijs.2.2.2.1
  let qM : {q : (Point → Point) × FullSpinGroup.Spin //
      IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2} :=
    ⟨(comp.affHom.base, comp.spin), hIso⟩
  let pSrc := eSrcMet.symm (Quot.mk _ qM)
  have hpSrc_eq : pSrc.1 = (ψ₂ (comp.affHom.base 0), comp.spin) := hMetInv qM
  rcases Quot.exists_rep (eSrcCalAff pSrc) with ⟨qC, hqC_rep⟩
  let h_CanRf : CalibratedAffineHom (Fin n_can₁) (Fin n_can₂) := qC.1.1
  have hCanRf_pair : (ψ₂ (h_CanRf.base 0), qC.1.2) = (ψ₂ (comp.affHom.base 0), comp.spin) := by
    have h1 := hCalInv qC
    rw [hqC_rep, eSrcCalAff.symm_apply_apply] at h1
    exact h1.symm.trans hpSrc_eq
  have hCanRf_spin : qC.1.2 = comp.spin := congrArg Prod.snd hCanRf_pair
  have hCanRf_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q_can₁)
      (opToCalibratedAffine Q_can₂) ρ' E₂ φ₂ ψ₂ h_CanRf comp.spin := by
    rw [← hCanRf_spin]; exact qC.2
  have hCanRf_iso : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ h_CanRf.base comp.spin :=
    (hArrToIsoQ h_CanRf comp.spin hCanRf_arr).1
  have hCanRf_base_eq : h_CanRf.base =ᶠ[𝓝 (0 : MPt)] comp.affHom.base := by
    let qM' : {q : (Point → Point) × FullSpinGroup.Spin //
        IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2} :=
      ⟨(h_CanRf.base, comp.spin), hCanRf_iso⟩
    have hSub : eSrcMet.symm (Quot.mk _ qM') = eSrcMet.symm (Quot.mk _ qM) := by
      apply Subtype.ext
      rw [hMetInv qM', hMetInv qM]
      have hfst : ψ₂ (h_CanRf.base 0) = ψ₂ (comp.affHom.base 0) := congrArg Prod.fst hCanRf_pair
      exact Prod.ext hfst rfl
    let MetTy := {q : (Point → Point) × FullSpinGroup.Spin //
        IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
    have hQuot : Quot.mk (fun q₁ q₂ : MetTy => PhysicalSpinArrowGermEq q₁.1 q₂.1) qM' = Quot.mk _ qM :=
      eSrcMet.symm.injective hSub
    let S : Setoid MetTy :=
      ⟨fun q₁ q₂ => PhysicalSpinArrowGermEq q₁.1 q₂.1,
       ⟨fun _ => ⟨EventuallyEq.rfl, rfl⟩,
        fun h => ⟨h.1.symm, h.2.symm⟩,
        fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩⟩
    have hRel : PhysicalSpinArrowGermEq qM'.1 qM.1 := @Quotient.exact _ S qM' qM hQuot
    exact hRel.1
  have hArr_parts := (h57eq.2.1.1 ι κ (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
    ρ' E₂ φ₂ ψ₂ comp.affHom comp.spin).1 hArr
  have hComp0_in_W₂ : comp.affHom.base 0 ∈ W₂ := by
    have hball : ψ₂ (comp.affHom.base 0) ∈ Metric.ball (0 : Point) ρ_W :=
      Metric.ball_subset_ball (hρ'_le.trans hρsq_le_W) hArr_parts.1.2.1
    rw [← hArr_parts.1.2.2.1]
    exact hρW_sub hball
  have hPbO2_obj : IsCalibratedAffineObject Λ
      (calibratedAffineBasePullback comp.affHom.base (opToCalibratedAffine O₂)) :=
    (hPbAdm_O2 comp.affHom.base comp.spin hArr_parts.1.1
      (Metric.ball_subset_ball (hρ'_le.trans hρsq_le_O2) hArr_parts.1.2.1)
      hArr_parts.1.2.2.1 hArr_parts.1.2.2.2).1
  have hPbQ2_comp_obj : IsCalibratedAffineObject Λ
      (calibratedAffineBasePullback comp.affHom.base (opToCalibratedAffine Q_can₂)) :=
    (hPbAdm_Q2 comp.affHom.base comp.spin hArr_parts.1.1
      (Metric.ball_subset_ball (hρ'_le.trans hρsq_le_Q2) hArr_parts.1.2.1)
      hArr_parts.1.2.2.1 hArr_parts.1.2.2.2).1
  have hSide1_base : (h4CompAffHom (opToCalibratedAffine O₂) comp.affHom h_beta₂).base =
      comp.affHom.base := by
    funext x; change h_beta₂.base (comp.affHom.base x) = comp.affHom.base x; simp [hBeta₂Base]
  have hSide1_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁)
      (opToCalibratedAffine Q_can₂) ρ' E₂ φ₂ ψ₂
      (h4CompAffHom (opToCalibratedAffine O₂) comp.affHom h_beta₂) comp.spin := by
    rw [h57eq.2.1.1]
    refine ⟨by simpa [hSide1_base] using hArr_parts.1, ?_⟩
    rw [hSide1_base]
    have hHomEq :
        { h4CompAffHom (opToCalibratedAffine O₂) comp.affHom h_beta₂ with base := id } =
        h4CompAffHom (calibratedAffineBasePullback comp.affHom.base (opToCalibratedAffine O₂))
          { comp.affHom with base := id } h_beta₂ := by
      have hbase : (id : MPt → MPt) = fun x => h_beta₂.base x := by
        funext x; simp [hBeta₂Base]
      exact congrArg (fun b =>
        ({ h4CompAffHom (opToCalibratedAffine O₂) comp.affHom h_beta₂ with base := b } :
          CalibratedAffineHom ι (Fin n_can₂))) hbase
    rw [hHomEq]
    exact hh4affcomp Λ ι κ (Fin n_can₂) (opToCalibratedAffine O₁)
      (calibratedAffineBasePullback comp.affHom.base (opToCalibratedAffine O₂))
      (calibratedAffineBasePullback comp.affHom.base (opToCalibratedAffine Q_can₂))
      { comp.affHom with base := id } h_beta₂ hC₁ hPbO2_obj hPbQ2_comp_obj
      hArr_parts.2 (hPb₂ comp.affHom.base hArr_parts.1.1 hComp0_in_W₂)
  have hCanRf_parts := (h57eq.2.1.1 (Fin n_can₁) (Fin n_can₂) (opToCalibratedAffine Q_can₁)
    (opToCalibratedAffine Q_can₂) ρ' E₂ φ₂ ψ₂ h_CanRf comp.spin).1 hCanRf_arr
  have hPbQ2_rf_obj : IsCalibratedAffineObject Λ
      (calibratedAffineBasePullback h_CanRf.base (opToCalibratedAffine Q_can₂)) :=
    (hPbAdm_Q2 h_CanRf.base comp.spin hCanRf_parts.1.1
      (Metric.ball_subset_ball (hρ'_le.trans hρsq_le_Q2) hCanRf_parts.1.2.1)
      hCanRf_parts.1.2.2.1 hCanRf_parts.1.2.2.2).1
  have hSide2_base : (h4CompAffHom (opToCalibratedAffine Q_can₁) h_beta₁ h_CanRf).base =
      h_CanRf.base := by
    funext x; change h_CanRf.base (h_beta₁.base x) = h_CanRf.base x; simp [hBeta₁Base]
  have hSide2_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁)
      (opToCalibratedAffine Q_can₂) ρ' E₂ φ₂ ψ₂
      (h4CompAffHom (opToCalibratedAffine Q_can₁) h_beta₁ h_CanRf) comp.spin := by
    rw [h57eq.2.1.1]
    refine ⟨by simpa [hSide2_base] using hCanRf_parts.1, ?_⟩
    rw [hSide2_base]
    have hHomEq :
        { h4CompAffHom (opToCalibratedAffine Q_can₁) h_beta₁ h_CanRf with base := id } =
        h4CompAffHom (opToCalibratedAffine Q_can₁) h_beta₁ { h_CanRf with base := id } := by
      have hbase : (id : MPt → MPt) = fun x => h_beta₁.base x := by
        funext x; simp [hBeta₁Base]
      exact congrArg (fun b =>
        ({ h4CompAffHom (opToCalibratedAffine Q_can₁) h_beta₁ h_CanRf with base := b } :
          CalibratedAffineHom ι (Fin n_can₂))) hbase
    rw [hHomEq]
    exact hh4affcomp Λ ι (Fin n_can₁) (Fin n_can₂) (opToCalibratedAffine O₁)
      (opToCalibratedAffine Q_can₁)
      (calibratedAffineBasePullback h_CanRf.base (opToCalibratedAffine Q_can₂))
      h_beta₁ { h_CanRf with base := id } hC₁ hCQcan₁ hPbQ2_rf_obj
      hBeta₁Cmp hCanRf_parts.2
  have hNatSq : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁)
      (opToCalibratedAffine Q_can₂)
      (h4CompAffHom (opToCalibratedAffine O₂) comp.affHom h_beta₂, comp.spin)
      (h4CompAffHom (opToCalibratedAffine Q_can₁) h_beta₁ h_CanRf, comp.spin) :=
    (hEquiv_Q2 ι κ_can₁ hfin₁ (opToCalibratedAffine O₁) S_can₁ g₁
      hC₁ hRec₁ hRayObj₁ hRayRec₁ ρ' hρ'_pos (hρ'_le.trans hρsq_le_Q2)).2.1
      _ _ comp.spin comp.spin hSide1_arr hSide2_arr
      (by rw [hSide1_base, hSide2_base]; exact hCanRf_base_eq.symm) rfl
  exact ⟨κ_can₁, hfin₁, n_can₁, S_can₁, C_can₁, Q_can₁, h_can_to₁, h_can_from₁,
    κ_can₂, hfin₂, n_can₂, S_can₂, C_can₂, Q_can₂, h_can_to₂, h_can_from₂,
    h_beta₁, h_betaInv₁, h_beta₂, h_betaInv₂, h_CanRf,
    hCanModel₁, hCanModel₂,
    hBeta₁Cmp, hBeta₁Base, hBetaInv₁Cmp, hBetaInv₁Base, hBeta₁Rt1, hBeta₁Rt2,
    hBeta₂Cmp, hBeta₂Base, hBetaInv₂Cmp, hBetaInv₂Base, hBeta₂Rt1, hBeta₂Rt2,
    hCanRf_arr, hCanRf_base_eq, hSide1_arr, hSide2_arr, hNatSq⟩


private theorem j6_part3a_naturality
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h42hit : T_4_2_hit_atlas)
    (h42rep : T_4_2_flow_reparam)
    (h42uniq : T_4_2_geodesic_unique)
    (h57eq : T_5_7_calibrated_affine_equivalence_v1)
    (hh4affcomp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1) :
    ∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' →
      ∀ (O₂ : IndependentOperatorTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
        IsIndependentOperatorObjectV2 Λ O₂ →
        CalibratedAffineRecovers (opToCalibratedAffine O₂) g₂ →
        IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
        ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
          IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
          ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧
            ∀ (ι α β : Type) [Fintype α] [Fintype β]
              (O₁ : IndependentOperatorTuple ι) (g₁ : MetricField),
              IsIndependentOperatorObjectV2 Λ O₁ →
              CalibratedAffineRecovers (opToCalibratedAffine O₁) g₁ →
              ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' →
                ∀ (comp : OpPhysicalComparison ι κ)
                  {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
                  (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
                  (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O₂)
                    (fun _ => comp.affHom.base 0) rt),
                  IsRootedOpPhysicalComparisonV1 O₁ O₂ ρ' E₂ φ₂ ψ₂ comp Cs Ct →
                    J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp := by
  intro Λ κ κ' hfin' O₂ S₂ g₂ hO₂ hRec₂ hS₂ hRay₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm
  have hEin₂ : IsMarkedEinsteinGerm Λ g₂ := j6_einstein_of_recovers hi3b hO₂ hRec₂
  rcases hj2.2.2.2.2.1.1 Λ κ κ' hfin' O₂ S₂ g₂ hO₂ hRec₂ hS₂ hRay₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm with
    ⟨ρ_j2, hJ2p⟩
  rcases j6_part3a_nat_square hj6a hi3b h57eq hh4affcomp hO₂ hRec₂ hS₂ hRay₂ hAdm with ⟨ρ_sq, hSqp⟩
  rcases j6_target_curved_data hj6a hj2 h42hit hEin₂ hAdm with ⟨wT, hTgt⟩
  have hTgt1 := hTgt.2.2.2.2.2
  have hTgt2 := hTgt1.2.2.2.2.2.2.2
  have hTgt3 := hTgt2.2.2.2
  let ρ_hit2 : ℝ := wT.2.2.2.2
  have hρhit2_pos : 0 < ρ_hit2 := hTgt.2.2.2.2.1
  let ρ₂' : ℝ := min ρ_j2 (min ρ_sq ρ_hit2)
  have hρ₂'_pos : 0 < ρ₂' := lt_min hJ2p.1 (lt_min hSqp.1 hρhit2_pos)
  have hρ₂'_le_j2 : ρ₂' ≤ ρ_j2 := min_le_left _ _
  have hρ₂'_le_sq : ρ₂' ≤ ρ_sq := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₂'_le_hit2 : ρ₂' ≤ ρ_hit2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ₂', hρ₂'_pos, hρ₂'_le_j2.trans hJ2p.2.1, ?_⟩
  intro ι α β _ _ O₁ g₁ hO₁ hRec₁ ρ' hρ'_pos hρ'_le comp rs rt Cs Ct hRoot
  have hJ2 := hJ2p.2.2 ι α β O₁ g₁ hO₁ hRec₁ ρ' hρ'_pos (hρ'_le.trans hρ₂'_le_j2) comp Cs Ct hRoot
  have hEin₁ : IsMarkedEinsteinGerm Λ g₁ := j6_einstein_of_recovers hi3b hO₁ hRec₁
  have hΦ0_bd : ‖comp.affHom.base 0‖ < min wT.2.2.2.1 (wT.1.2.2.1.2.2.2.2 / 500) := by
    rw [← hJ2.2.1.2.2.1]
    exact hTgt3.2.2.2.2.2 _ (Metric.ball_subset_ball (hρ'_le.trans hρ₂'_le_hit2) hJ2.2.1.2.1)
  have hCurved := j6_curved_bundle_naturality hj6a hj2 hi3a h42hit h42rep h42uniq
    hEin₁ hJ2.2.1 hTgt.1 hTgt.2.1 hTgt.2.2.1 hTgt.2.2.2.1 hTgt1.1 hTgt1.2.1 hTgt1.2.2.1
    hTgt1.2.2.2.1 hTgt1.2.2.2.2.1 hTgt1.2.2.2.2.2.1 hTgt1.2.2.2.2.2.2.1 hTgt2.1
    hTgt2.2.1 hTgt2.2.2.1 hTgt3.1 hTgt3.2.1 hTgt3.2.2.1 hTgt3.2.2.2.1 hTgt3.2.2.2.2.1 hΦ0_bd
  exact ⟨hJ2.1, hJ2.2.1,
    hSqp.2 O₁ g₁ hO₁ hRec₁ ρ' hρ'_pos (hρ'_le.trans hρ₂'_le_sq) comp hJ2.1 hJ2.2.1,
    hCurved,
    hJ2.2.2.1, hJ2.2.2.2.2.1, hJ2.2.2.2.2.2.1, hJ2.2.2.2.2.2.2.1,
    fun k a b => j6_part3a_pencil_equivariance hj4 hi3a comp.spin k a b,
    hJ2.2.2.2.2.2.2.2.1, hJ2.2.2.2.2.2.2.2.2⟩

/-! ### Part V Clause 1: Infinitesimal Hermitian Pairing, Schwarz-Reflected Curved Ray-ODE Conservation, and Curved Paired Cocycle -/

private theorem j6_part5a_dual_involution :
    (∀ Z : Fin 4 → ℂ, j7AntilinearDualComp (j7AntilinearDual Z) = Z) ∧
    (∀ W : Fin 4 → ℂ, j7AntilinearDual (j7AntilinearDualComp W) = W) := by
  constructor
  · intro Z; funext i
    fin_cases i <;>
      simp [j7AntilinearDual, j7AntilinearDualComp, j7HermitianH, j1Block4,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro W; funext i
    fin_cases i <;>
      simp [j7AntilinearDual, j7AntilinearDualComp, j7HermitianH, j1Block4,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem j6_part5a_infinitesimal_hermitian
    (c₁ : ℂ) (U₁ V₁ θ₁ : Matrix (Fin 2) (Fin 2) ℂ) :
    (i3FullLTConn c₁ U₁ V₁ θ₁).conjTranspose * j7HermitianH +
      j7HermitianH * i3FullLTConn (star c₁) (V₁.map star) (U₁.map star) θ₁.conjTranspose = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [i3FullLTConn, i3DiagSpinConn, i3SpinConnBlock, i3SpinConnBlockOver,
      i3Block4, i3Adjugate2, j7HermitianH, j1Block4, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply,
      Fin.sum_univ_four, map_mul, map_neg, Complex.conj_I]

private theorem j6_hasDerivAt_schwarz {f : ℂ → ℂ} {d t : ℂ}
    (hf : HasDerivAt f d (star t)) :
    HasDerivAt (fun s : ℂ => star (f (star s))) (star d) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hst_tend : Tendsto (star : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [star_zero] using (continuous_star.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun h hh => by
        simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, star_eq_zero] using hh)
  have hcomp := (continuous_star.tendsto d).comp (hf.comp hst_tend)
  refine hcomp.congr fun h => ?_
  simp only [Function.comp_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀,
    map_sub, map_add, Complex.conj_conj]

private theorem j6_part5a_ode_hermitian
    (D : Set ℂ) (Γ₁ Γ₂ G₁ G₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (hconv : Convex ℝ D) (hstar : ∀ t ∈ D, star t ∈ D)
    (hODE₁ : J2IsRayMatrixODEOn D Γ₁ G₁) (hODE₂ : J2IsRayMatrixODEOn D Γ₂ G₂)
    (hΓ : ∀ t ∈ D, (Γ₁ (star t)).conjTranspose * j7HermitianH + j7HermitianH * Γ₂ t = 0) :
    (∀ t ∈ D, (G₁ (star t)).conjTranspose * j7HermitianH * G₂ t = j7HermitianH) ∧
    (∀ t : ℝ, (t : ℂ) ∈ D →
      (G₁ (t : ℂ)).conjTranspose * j7HermitianH * G₂ (t : ℂ) = j7HermitianH) := by
  have hComplex : ∀ t ∈ D, (G₁ (star t)).conjTranspose * j7HermitianH * G₂ t = j7HermitianH := by
    intro t ht
    ext i j
    have hEq0 : ((G₁ (star (0 : ℂ))).conjTranspose * j7HermitianH * G₂ 0) i j = j7HermitianH i j := by
      simp [star_zero, hODE₁.2.1, hODE₂.2.1]
    rw [← hEq0]
    refine j6_const_of_hasDerivAt_zero
      (f := fun s => ((G₁ (star s)).conjTranspose * j7HermitianH * G₂ s) i j)
      hconv hODE₂.1 ht (fun u hu => ?_)
    have hEntry : (fun s => ((G₁ (star s)).conjTranspose * j7HermitianH * G₂ s) i j) =
        fun s => ∑ m : Fin 4, (∑ k : Fin 4, star (G₁ (star s) k i) * j7HermitianH k m) * G₂ s m j := by
      funext s; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hEntry]
    have hd1 : ∀ k : Fin 4, HasDerivAt (fun s => star (G₁ (star s) k i))
        (star (-(Γ₁ (star u) * G₁ (star u)) k i)) u := fun k =>
      j6_hasDerivAt_schwarz (hODE₁.2.2 (star u) (hstar u hu) k i)
    have hsum : HasDerivAt
        (fun s => ∑ m : Fin 4, (∑ k : Fin 4, star (G₁ (star s) k i) * j7HermitianH k m) * G₂ s m j)
        (∑ m : Fin 4,
          ((∑ k : Fin 4, star (-(Γ₁ (star u) * G₁ (star u)) k i) * j7HermitianH k m) * G₂ u m j +
           (∑ k : Fin 4, star (G₁ (star u) k i) * j7HermitianH k m) * (-(Γ₂ u * G₂ u) m j))) u :=
      HasDerivAt.fun_sum fun m _ =>
        (HasDerivAt.fun_sum fun k _ => (hd1 k).mul_const (j7HermitianH k m)).fun_mul
          (hODE₂.2.2 u hu m j)
    refine hsum.congr_deriv ?_
    have hMat0 :
        -((G₁ (star u)).conjTranspose * (Γ₁ (star u)).conjTranspose) * j7HermitianH * G₂ u +
          (G₁ (star u)).conjTranspose * j7HermitianH * (-(Γ₂ u * G₂ u)) = 0 := by
      calc -((G₁ (star u)).conjTranspose * (Γ₁ (star u)).conjTranspose) * j7HermitianH * G₂ u +
            (G₁ (star u)).conjTranspose * j7HermitianH * (-(Γ₂ u * G₂ u))
          = -(G₁ (star u)).conjTranspose *
              ((Γ₁ (star u)).conjTranspose * j7HermitianH + j7HermitianH * Γ₂ u) * G₂ u := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = 0 := by rw [hΓ u hu, Matrix.mul_zero, Matrix.zero_mul]
    have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) hMat0
    rw [Matrix.zero_apply] at hij
    rw [← hij]
    have hTerm1 : ∀ k : Fin 4, star (-(Γ₁ (star u) * G₁ (star u)) k i) =
        (-((G₁ (star u)).conjTranspose * (Γ₁ (star u)).conjTranspose)) i k := by
      intro k
      have hct := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (-M) i k)
        (Matrix.conjTranspose_mul (Γ₁ (star u)) (G₁ (star u)))
      simpa only [Matrix.neg_apply, Matrix.conjTranspose_apply, star_neg] using hct
    simp_rw [hTerm1]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply,
      Finset.sum_add_distrib]
  exact ⟨hComplex, fun t ht => by
    have h := hComplex (t : ℂ) ht
    simpa only [Complex.star_def, Complex.conj_ofReal] using h⟩

private theorem j6_part5a_curved_cocycle
    {ι : Type} (Λ₁ : ℂ) (g₁ g₂ : MetricField) (O₁ : ι → ι → Set (Fin 5 → ℂ))
    (L_F1 L_F2 : Point → Matrix (Fin 4) (Fin 4) ℂ)
    (F₁ F₂ : Point → Matrix Index Index ℂ)
    (γ₁ γ₂ : Point → Point → ℂ → Point)
    (P_LT1 P_LT2 : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (Tm : ℝ) (e : ι ≃ Bool × Bool)
    (φ₁ φ₂ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (σ_ch : ι → ι) (ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hPair : ∀ i j, ∀ w ∈ O₁ i j,
      let y₁ := hitBase (e i) w
      let y₁' := hitBase (e j) (φ₁ i j w)
      let k₁ := canonDir F₁ (e i) w
      let τ₁ := hitTime F₁ γ₁ Tm e φ₁ i j w
      let y₂ := hitBase (e (σ_ch i)) (ι_ray w)
      let y₂' := hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w))
      let k₂ := canonDir F₂ (e (σ_ch i)) (ι_ray w)
      let τ₂ := hitTime F₂ γ₂ Tm e φ₂ (σ_ch i) (σ_ch j) (ι_ray w)
      (L_F1 y₁).det = 1 ∧ (L_F1 y₁').det = 1 ∧
      (L_F2 y₂).det = 1 ∧ (L_F2 y₂').det = 1 ∧
      (L_F1 y₁).conjTranspose * j7HermitianH * L_F2 y₂ = j7HermitianH ∧
      (L_F1 y₁').conjTranspose * j7HermitianH * L_F2 y₂' = j7HermitianH ∧
      ‖τ₂‖ < Tm ∧ τ₁ = star τ₂ ∧
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
        (fun t => j6EinsteinLTConn Λ₁ g₁ F₁ (γ₁ y₁ k₁ t) (deriv (γ₁ y₁ k₁) t))
        (fun t => P_LT1 y₁ k₁ t) ∧
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
        (fun t => j6EinsteinLTConn (star Λ₁) g₂ F₂ (γ₂ y₂ k₂ t) (deriv (γ₂ y₂ k₂) t))
        (fun t => P_LT2 y₂ k₂ t) ∧
      (∀ t : ℂ, ‖t‖ < Tm →
        let ω₁ := j6FrameConn g₁ F₁ (γ₁ y₁ k₁ (star t)) (deriv (γ₁ y₁ k₁) (star t))
        let ω₂ := j6FrameConn g₂ F₂ (γ₂ y₂ k₂ t) (deriv (γ₂ y₂ k₂) t)
        SpinConnectionAlgebra.alpha ω₂ = (SpinConnectionAlgebra.beta ω₁).map star ∧
        SpinConnectionAlgebra.beta ω₂ = (SpinConnectionAlgebra.alpha ω₁).map star ∧
        i3SolderMat ((F₂ (γ₂ y₂ k₂ t))⁻¹.mulVec (deriv (γ₂ y₂ k₂) t)) =
          (i3SolderMat ((F₁ (γ₁ y₁ k₁ (star t)))⁻¹.mulVec
            (deriv (γ₁ y₁ k₁) (star t)))).conjTranspose)) :
    J6CurvedLorentzPairedCocycle O₁
      (j2RayLTTransition L_F1 F₁ γ₁ P_LT1 Tm e φ₁)
      (j2RayLTTransition L_F2 F₂ γ₂ P_LT2 Tm e φ₂)
      σ_ch ι_ray := by
  intro i j w hw
  rcases hPair i j w hw with ⟨_, hd1', _, hd2', hL, hL', hτ2_lt, hτ1_eq, hODE1, hODE2, hMatch⟩
  have hBall_star : ∀ t ∈ Metric.ball (0 : ℂ) Tm, star t ∈ Metric.ball (0 : ℂ) Tm := by
    intro t ht
    simpa only [Metric.mem_ball, dist_zero_right, norm_star] using ht
  have hΓ_pair : ∀ t ∈ Metric.ball (0 : ℂ) Tm,
      (j6EinsteinLTConn Λ₁ g₁ F₁ (γ₁ (hitBase (e i) w) (canonDir F₁ (e i) w) (star t))
        (deriv (γ₁ (hitBase (e i) w) (canonDir F₁ (e i) w)) (star t))).conjTranspose * j7HermitianH +
      j7HermitianH *
        j6EinsteinLTConn (star Λ₁) g₂ F₂
          (γ₂ (hitBase (e (σ_ch i)) (ι_ray w)) (canonDir F₂ (e (σ_ch i)) (ι_ray w)) t)
          (deriv (γ₂ (hitBase (e (σ_ch i)) (ι_ray w)) (canonDir F₂ (e (σ_ch i)) (ι_ray w))) t) = 0 := by
    intro t ht
    have ht' : ‖t‖ < Tm := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    rcases hMatch t ht' with ⟨hα, hβ, hθ⟩
    have hLam : star Λ₁ / 6 = star (Λ₁ / 6) := by
      simp only [Complex.star_def, map_div₀, map_ofNat]
    unfold j6EinsteinLTConn
    dsimp only
    rw [hLam, hα, hβ, hθ]
    exact j6_part5a_infinitesimal_hermitian (Λ₁ / 6) _ _ _
  have hP_star := (j6_part5a_ode_hermitian (Metric.ball (0 : ℂ) Tm) _ _ _ _
    (convex_ball 0 Tm) hBall_star hODE1 hODE2 hΓ_pair).1
    (hitTime F₂ γ₂ Tm e φ₂ (σ_ch i) (σ_ch j) (ι_ray w))
    (by simpa only [Metric.mem_ball, dist_zero_right] using hτ2_lt)
  have hP : (P_LT1 (hitBase (e i) w) (canonDir F₁ (e i) w) (hitTime F₁ γ₁ Tm e φ₁ i j w)).conjTranspose *
      j7HermitianH *
      P_LT2 (hitBase (e (σ_ch i)) (ι_ray w)) (canonDir F₂ (e (σ_ch i)) (ι_ray w))
        (hitTime F₂ γ₂ Tm e φ₂ (σ_ch i) (σ_ch j) (ι_ray w)) = j7HermitianH := by
    rwa [hτ1_eq]
  have h1'u : IsUnit (L_F1 (hitBase (e j) (φ₁ i j w))).det := by rw [hd1']; exact isUnit_one
  have h2'u : IsUnit (L_F2 (hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w)))).det := by
    rw [hd2']; exact isUnit_one
  have hInvPair : ((L_F1 (hitBase (e j) (φ₁ i j w)))⁻¹).conjTranspose * j7HermitianH *
      (L_F2 (hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w))))⁻¹ = j7HermitianH := by
    have hL1c : ((L_F1 (hitBase (e j) (φ₁ i j w)))⁻¹).conjTranspose *
        (L_F1 (hitBase (e j) (φ₁ i j w))).conjTranspose = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ h1'u, Matrix.conjTranspose_one]
    calc ((L_F1 (hitBase (e j) (φ₁ i j w)))⁻¹).conjTranspose * j7HermitianH *
          (L_F2 (hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w))))⁻¹
        = ((L_F1 (hitBase (e j) (φ₁ i j w)))⁻¹).conjTranspose *
          ((L_F1 (hitBase (e j) (φ₁ i j w))).conjTranspose * j7HermitianH *
            L_F2 (hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w)))) *
          (L_F2 (hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w))))⁻¹ := by
          rw [hL']
      _ = (((L_F1 (hitBase (e j) (φ₁ i j w)))⁻¹).conjTranspose *
            (L_F1 (hitBase (e j) (φ₁ i j w))).conjTranspose) * j7HermitianH *
          (L_F2 (hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w))) *
            (L_F2 (hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w))))⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = j7HermitianH := by
          rw [hL1c, Matrix.mul_nonsing_inv _ h2'u, Matrix.one_mul, Matrix.mul_one]
  unfold j2RayLTTransition
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc _
      = (L_F1 (hitBase (e i) w)).conjTranspose *
        ((P_LT1 (hitBase (e i) w) (canonDir F₁ (e i) w) (hitTime F₁ γ₁ Tm e φ₁ i j w)).conjTranspose *
          (((L_F1 (hitBase (e j) (φ₁ i j w)))⁻¹).conjTranspose * j7HermitianH *
            (L_F2 (hitBase (e (σ_ch j)) (φ₂ (σ_ch i) (σ_ch j) (ι_ray w))))⁻¹) *
          P_LT2 (hitBase (e (σ_ch i)) (ι_ray w)) (canonDir F₂ (e (σ_ch i)) (ι_ray w))
            (hitTime F₂ γ₂ Tm e φ₂ (σ_ch i) (σ_ch j) (ι_ray w))) *
        L_F2 (hitBase (e (σ_ch i)) (ι_ray w)) := by
        simp only [Matrix.mul_assoc]
    _ = (L_F1 (hitBase (e i) w)).conjTranspose * j7HermitianH *
        L_F2 (hitBase (e (σ_ch i)) (ι_ray w)) := by
        rw [hInvPair, hP]
    _ = j7HermitianH := hL

/-! ### Main Theorem Assembly: Strictly 1 Public Declaration Matching Exact `--uses` Binder Order -/

/-- Solution proof of **Helper Theorem J.6b** (`T_j_6b_curved_lt_naturality_and_lorentz_ode_v1`). -/
theorem S_j_6b_curved_lt_naturality_and_lorentz_ode_v1_v1
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (hi3b : T_i_3_projective_infinity_tractor_equivalence_v1)
    (h42hit : T_4_2_hit_atlas)
    (h42rep : T_4_2_flow_reparam)
    (h42uniq : T_4_2_geodesic_unique)
    (h57eq : T_5_7_calibrated_affine_equivalence_v1)
    (hh4affcomp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1) :
    T_j_6b_curved_lt_naturality_and_lorentz_ode_v1 :=
  ⟨⟨j6_part3a_naturality hj6a hj2 hj4 hi3a hi3b h42hit h42rep h42uniq h57eq hh4affcomp,
    j6_part3b_moving⟩,
   ⟨j6_part5a_dual_involution.1, j6_part5a_dual_involution.2,
    j6_part5a_infinitesimal_hermitian, j6_part5a_ode_hermitian,
    j6_part5a_curved_cocycle⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
