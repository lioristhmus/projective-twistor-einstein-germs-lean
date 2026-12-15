module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_canonical
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_incidence_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_normal_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_twist_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_rulings
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_object_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_frame_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_comparison_frame_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Matrix

/-!
# Proof of `T_8_3_ray_affine_pullback_v1` (Section 8.3 Block RA Core: Moving Base Pullback Equivalences)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualNonlinearMetricPullback Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Matrix, Inverse-Function, Analyticity, and Spinor Helpers -/

private abbrev RAAngular := ℂ × ℂ
private abbrev RAIncidence := MPt × RAAngular
private abbrev RARayConn := MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)
private abbrev RARayVec := Fin 6 → ℂ
private abbrev RARayMat := Matrix (Fin 6) (Fin 6) ℂ
private abbrev RATangentMat := Matrix FixedTangent.Index FixedTangent.Index ℂ

private def ra_pbInc (F : MPt → MPt) (p : RAIncidence) : RAIncidence := (F p.1, p.2)

private def ra_pbIncCLM (L : MPt →L[ℂ] MPt) : RAIncidence →L[ℂ] RAIncidence :=
  (L.comp (ContinuousLinearMap.fst ℂ MPt RAAngular)).prod
    (ContinuousLinearMap.snd ℂ MPt RAAngular)

private lemma ra_pbInc_deriv {F : MPt → MPt} {p : RAIncidence}
    (hF : DifferentiableAt ℂ F p.1) :
    HasFDerivAt (ra_pbInc F) (ra_pbIncCLM (fderiv ℂ F p.1)) p :=
  (hF.hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd

private lemma ra_mulVec_single_one {m n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Semiring R] (M : Matrix m n R) (i : m) (j : n) :
    M.mulVec (Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma ra_toMatrix'_toLin' {m : Type*} [Fintype m] [DecidableEq m]
    {R : Type*} [CommSemiring R] (M : Matrix m m R) :
    LinearMap.toMatrix' (Matrix.toLin' M) = M := by
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.toLin'_apply, ra_mulVec_single_one]

private lemma ra_jacobian_id (x : Point) : jacobian id x = 1 := by
  unfold jacobian
  rw [fderiv_id]
  exact LinearMap.toMatrix'_id

private lemma ra_pullback_id (h : MetricField) (x : Point) : pullback id h =ᶠ[𝓝 x] h := by
  refine Eventually.of_forall fun y => ?_
  unfold pullback
  rw [ra_jacobian_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

private lemma ra_jacobian_analyticAt {F : Point → Point} {x : Point}
    (hF : AnalyticAt ℂ F x) (a b : Index) :
    AnalyticAt ℂ (fun y => jacobian F y a b) x := by
  have hfun : (fun y => jacobian F y a b) =
      fun y => ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
        (ContinuousLinearMap.apply ℂ Point (Pi.single b (1 : ℂ)))) (fderiv ℂ F y) := by
    funext y
    change (LinearMap.toMatrix' (fderiv ℂ F y).toLinearMap) a b = _
    rw [LinearMap.toMatrix'_apply]
    rfl
  rw [hfun]
  exact (((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
    (ContinuousLinearMap.apply ℂ Point (Pi.single b (1 : ℂ)))).analyticAt (fderiv ℂ F x)).comp
    hF.fderiv

private lemma ra_jacobian_comp {F G : Point → Point} {x : Point}
    (hF : DifferentiableAt ℂ F (G x)) (hG : DifferentiableAt ℂ G x) :
    jacobian (fun y => F (G y)) x = jacobian F (G x) * jacobian G x := by
  unfold jacobian
  have hd : fderiv ℂ (fun y => F (G y)) x = (fderiv ℂ F (G x)).comp (fderiv ℂ G x) :=
    (hF.hasFDerivAt.comp x hG.hasFDerivAt).fderiv
  rw [hd]
  exact LinearMap.toMatrix'_comp (fderiv ℂ F (G x)).toLinearMap (fderiv ℂ G x).toLinearMap

private lemma ra_pullback_comp {F G : Point → Point} {h : MetricField} {x : Point}
    (hF : DifferentiableAt ℂ F (G x)) (hG : DifferentiableAt ℂ G x) :
    pullback (fun y => F (G y)) h x = pullback G (pullback F h) x := by
  unfold pullback
  rw [ra_jacobian_comp hF hG, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private lemma ra_jacobian_unit_of_det {F : MPt → MPt} {x₀ : MPt}
    (hF : AnalyticAt ℂ F x₀) (hdet : (jacobian F x₀).det ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, IsUnit (jacobian F x).det := by
  have hc : ContinuousAt (jacobian F) x₀ :=
    continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => (ra_jacobian_analyticAt hF a b).continuousAt
  have hDet : Continuous (Matrix.det : RATangentMat → ℂ) := continuous_id.matrix_det
  have hc' : ContinuousAt (fun y => (jacobian F y).det) x₀ := hDet.continuousAt.comp hc
  exact (hc'.eventually_ne hdet).mono fun _ hx => isUnit_iff_ne_zero.mpr hx

private lemma ra_jacobian_bijective (F : MPt → MPt) (x : MPt) (hJ : IsUnit (jacobian F x).det) :
    Function.Bijective (fderiv ℂ F x) := by
  have hL (v : MPt) : (jacobian F x).mulVec v = fderiv ℂ F x v :=
    LinearMap.toMatrix'_mulVec _ _
  refine ⟨?_, ?_⟩
  · intro u v h
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hJ)
    simpa only [hL] using h
  · intro v
    refine ⟨((jacobian F x)⁻¹).mulVec v, ?_⟩
    rw [← hL, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec]

private def ra_jacobianCLE (F : Point → Point) (x : Point)
    (hU : IsUnit (jacobian F x).det) : Point ≃L[ℂ] Point :=
  (LinearEquiv.ofLinearMap (Matrix.toLin' (jacobian F x)) (Matrix.toLin' (jacobian F x)⁻¹)
    (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ hU, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ hU, Matrix.toLin'_one])).toContinuousLinearEquiv

private lemma ra_jacobianCLE_coe (F : Point → Point) (x : Point)
    (hU : IsUnit (jacobian F x).det) :
    (ra_jacobianCLE F x hU : Point →L[ℂ] Point) = fderiv ℂ F x := by
  apply ContinuousLinearMap.ext; intro v
  change (LinearMap.toMatrix' (fderiv ℂ F x).toLinearMap).mulVec v = fderiv ℂ F x v
  exact LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v

private lemma ra_local_inverse_analytic (hOsg : T_holo_osgood) {F : Point → Point} {a : Point}
    (hF : AnalyticAt ℂ F a) (hdet : (jacobian F a).det ≠ 0) :
    ∃ G : Point → Point,
      AnalyticAt ℂ G (F a) ∧
      G (F a) = a ∧
      (fun x => G (F x)) =ᶠ[𝓝 a] id ∧
      (fun y => F (G y)) =ᶠ[𝓝 (F a)] id := by
  let L_eq : Point ≃L[ℂ] Point := ra_jacobianCLE F a (isUnit_iff_ne_zero.mpr hdet)
  have hstrict : HasStrictFDerivAt F (L_eq : Point →L[ℂ] Point) a := by
    rw [ra_jacobianCLE_coe]; exact hF.hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph F
  have ha_src : a ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hFa_tgt : F a ∈ e.target := e.map_source ha_src
  have he_left : e.symm (F a) = a := e.left_inv ha_src
  have htend : Tendsto e.symm (𝓝 (F a)) (𝓝 a) := by
    have hc := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hFa_tgt)).tendsto
    rwa [he_left] at hc
  have hEv : ∀ᶠ y in 𝓝 (F a),
      y ∈ e.target ∧ AnalyticAt ℂ F (e.symm y) ∧ IsUnit (jacobian F (e.symm y)).det := by
    filter_upwards [e.open_target.mem_nhds hFa_tgt, htend.eventually hF.eventually_analyticAt,
      htend.eventually (ra_jacobian_unit_of_det hF hdet)] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨W, hW_sub, hW_open, hFa_W⟩ := eventually_nhds_iff.mp hEv
  have hDiffW : ∀ y ∈ W, DifferentiableAt ℂ e.symm y := by
    intro y hy
    obtain ⟨hy_tgt, hFy_ana, hJy_unit⟩ := hW_sub y hy
    let Ly := ra_jacobianCLE F (e.symm y) hJy_unit
    have hstrict_y : HasStrictFDerivAt F (Ly : Point →L[ℂ] Point) (e.symm y) := by
      rw [ra_jacobianCLE_coe]; exact hFy_ana.hasStrictFDerivAt
    let ey := hstrict_y.toOpenPartialHomeomorph F
    have hFes : F (e.symm y) = y := e.right_inv hy_tgt
    have hloc_d : HasStrictFDerivAt (hstrict_y.localInverse F Ly (e.symm y))
        (Ly.symm : Point →L[ℂ] Point) y := by
      have h1 := hstrict_y.to_localInverse
      rwa [hFes] at h1
    have hct : ContinuousAt e.symm y :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy_tgt)
    have hloc_ev : e.symm =ᶠ[𝓝 y] hstrict_y.localInverse F Ly (e.symm y) := by
      have hsrc_mem : ey.source ∈ 𝓝 (e.symm y) :=
        ey.open_source.mem_nhds hstrict_y.mem_toOpenPartialHomeomorph_source
      filter_upwards [e.open_target.mem_nhds hy_tgt, hct.tendsto.eventually hsrc_mem] with z hz hzs
      have hli : ey.symm (ey (e.symm z)) = e.symm z := ey.left_inv hzs
      change hstrict_y.localInverse F Ly (e.symm y) (F (e.symm z)) = e.symm z at hli
      have hFez : F (e.symm z) = z := e.right_inv hz
      rw [hFez] at hli
      exact hli.symm
    exact (hloc_d.hasFDerivAt.congr_of_eventuallyEq hloc_ev).differentiableAt
  have hAna_coord : ∀ idx : Index, AnalyticAt ℂ (fun y => e.symm y idx) (F a) := by
    intro idx
    have hd : DifferentiableOn ℂ (fun y => e.symm y idx) W := fun y hy =>
      ((ContinuousLinearMap.proj idx : Point →L[ℂ] ℂ).differentiableAt.comp y
        (hDiffW y hy)).differentiableWithinAt
    exact hOsg Point W (fun y => e.symm y idx) hW_open hd (F a) hFa_W
  have hG_ana : AnalyticAt ℂ e.symm (F a) := by
    have hsum : (e.symm : Point → Point) =
        fun y => ∑ idx : Index, e.symm y idx • Pi.single idx (1 : ℂ) := by
      funext y idx
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact Finset.analyticAt_fun_sum Finset.univ fun idx _ =>
      (hAna_coord idx).smul analyticAt_const
  refine ⟨e.symm, hG_ana, he_left, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds ha_src] with x hx
    exact e.left_inv hx
  · filter_upwards [e.open_target.mem_nhds hFa_tgt] with y hy
    exact e.right_inv hy

private lemma ra_right_inv_of_left_inv {φ ψ : Point → Point} {a : Point}
    (hφ : AnalyticAt ℂ φ a) (hψ : AnalyticAt ℂ ψ (φ a))
    (hleft : (fun x => ψ (φ x)) =ᶠ[𝓝 a] id) :
    (fun z => φ (ψ z)) =ᶠ[𝓝 (φ a)] id := by
  have hJmul : jacobian ψ (φ a) * jacobian φ a = 1 := by
    rw [← ra_jacobian_comp hψ.differentiableAt hφ.differentiableAt]
    unfold jacobian
    rw [Filter.EventuallyEq.fderiv_eq hleft, fderiv_id]
    exact LinearMap.toMatrix'_id
  have hdetφ : (jacobian φ a).det ≠ 0 := by
    intro hz
    have h1 := congrArg Matrix.det hJmul
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  let L_eq : Point ≃L[ℂ] Point := ra_jacobianCLE φ a (isUnit_iff_ne_zero.mpr hdetφ)
  have hstrict : HasStrictFDerivAt φ (L_eq : Point →L[ℂ] Point) a := by
    rw [ra_jacobianCLE_coe]; exact hφ.hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph φ
  have ha_src : a ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hφa_tgt : φ a ∈ e.target := e.map_source ha_src
  have he_left : e.symm (φ a) = a := e.left_inv ha_src
  have htend : Tendsto e.symm (𝓝 (φ a)) (𝓝 a) := by
    have hc := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hφa_tgt)).tendsto
    rwa [he_left] at hc
  filter_upwards [e.open_target.mem_nhds hφa_tgt, htend.eventually hleft] with z hz hle
  have hz' : φ (e.symm z) = z := e.right_inv hz
  have hle' : ψ (φ (e.symm z)) = e.symm z := hle
  rw [hz'] at hle'
  change φ (ψ z) = z
  rw [hle', hz']

private lemma ra_det_metric : FixedTangent.metric.det ≠ 0 :=
  isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)

private lemma ra_det_ne_zero_of_orth {M g : RATangentMat}
    (horth : Mᵀ * g * M = FixedTangent.metric) : M.det ≠ 0 := by
  intro hz
  have h1 := congrArg Matrix.det horth
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hz, zero_mul, zero_mul] at h1
  exact ra_det_metric h1.symm

private lemma ra_vectorMatrix_orth (A : FullSpinGroup.Spin) :
    (FullSpinGroup.vectorMatrix A)ᵀ * FixedTangent.metric * FullSpinGroup.vectorMatrix A =
      FixedTangent.metric := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hcol := FullSpinGroup.metric_columns_preserved A a b
  rw [← hcol, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma ra_metricPair_mulVec (M g : RATangentMat) (u v : Point) :
    metricPair g (M.mulVec u) (M.mulVec v) = metricPair (Mᵀ * g * M) u v := by
  unfold metricPair
  symm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma ra_metricPair_vectorAction (A : FullSpinGroup.Spin) (u v : Point) :
    metricPair FixedTangent.metric u (FullSpinGroup.vectorAction A v) =
      metricPair FixedTangent.metric (FullSpinGroup.vectorAction A⁻¹ u) v := by
  have horth : (FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric *
      FullSpinGroup.vectorMatrix A⁻¹ = FixedTangent.metric := ra_vectorMatrix_orth A⁻¹
  have h1 : metricPair FixedTangent.metric u (FullSpinGroup.vectorAction A v) =
      dotProduct u ((FixedTangent.metric * FullSpinGroup.vectorMatrix A).mulVec v) := by
    unfold metricPair
    change dotProduct u (FixedTangent.metric.mulVec ((FullSpinGroup.vectorMatrix A).mulVec v)) = _
    rw [Matrix.mulVec_mulVec]
  have h2 : metricPair FixedTangent.metric (FullSpinGroup.vectorAction A⁻¹ u) v =
      dotProduct u (((FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric).mulVec v) := by
    unfold metricPair
    change dotProduct ((FullSpinGroup.vectorMatrix A⁻¹).mulVec u) (FixedTangent.metric.mulVec v) = _
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, h2]
  congr 2
  calc
    FixedTangent.metric * FullSpinGroup.vectorMatrix A
      = ((FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric *
          FullSpinGroup.vectorMatrix A⁻¹) * FullSpinGroup.vectorMatrix A := by rw [horth]
    _ = (FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric *
          (FullSpinGroup.vectorMatrix A⁻¹ * FullSpinGroup.vectorMatrix A) := by
        simp only [Matrix.mul_assoc]
    _ = (FullSpinGroup.vectorMatrix A⁻¹)ᵀ * FixedTangent.metric := by
        rw [← FullSpinGroup.vectorMatrix_mul, inv_mul_cancel, FullSpinGroup.vectorMatrix_one,
          Matrix.mul_one]

private lemma ra_p1Spinor_ne_zero (a : Bool) (z : ℂ) : p1Spinor a z ≠ 0 := by
  intro h
  have h1 := congrFun h (p1Hat a)
  simp [p1Spinor] at h1

private lemma ra_p1Spinor_of_p1Same {a a' : Bool} {z z' : ℂ} (h : P1Same a z a' z') :
    ∃ s : ℂ, s ≠ 0 ∧ p1Spinor a z = s • p1Spinor a' z' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact ⟨1, one_ne_zero, by simp⟩
  · refine ⟨z, hz, ?_⟩
    funext s
    cases a <;> cases a'
    · exact absurd rfl hne
    · fin_cases s <;> simp [p1Spinor, p1Hat, hz]
    · fin_cases s <;> simp [p1Spinor, p1Hat, hz]
    · exact absurd rfl hne

private lemma ra_rayKodModel_smul_left (s : ℂ) (lam π : Fin 2 → ℂ) (v : MPt) :
    s * rayKodModel lam π v = rayKodModel (s • lam) π v := by
  unfold rayKodModel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma ra_rayKodModel_smul_right (s : ℂ) (lam π : Fin 2 → ℂ) (v : MPt) :
    s * rayKodModel lam π v = rayKodModel lam (s • π) v := by
  unfold rayKodModel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma ra_metricPair_nullDir_eq_rayKodModel (lam π : Fin 2 → ℂ) (v : MPt) :
    metricPair FixedTangent.metric (spinCovector lam π) v = rayKodModel lam π v := by
  unfold metricPair rayKodModel
  simp only [dotProduct, Matrix.mulVec, spinCovector, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have hsym : FixedTangent.metric q p = FixedTangent.metric p q := by
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp [FixedTangent.metric, epsilonLower]
  rw [hsym]
  ring

/-! ### Part 2: Moving Base Pullback and Equivalence with Fixed-Mark Ray Comparisons -/

private lemma ra_pullback_skyKod {ι : Type} {φ α}
    {Q : MPt → Bool → Bool → RAAngular → ι × (Fin 5 → ℂ)}
    {F : MPt → MPt} {x : MPt} {a b : Bool} {z : RAAngular} {j : ι}
    (hF : DifferentiableAt ℂ F x)
    (hq : DifferentiableAt ℂ (fun p : RAIncidence => atlasCoord φ (Q p.1 a b p.2) j) (F x, z))
    (v : MPt) :
    skyKod φ α (fun y => Q (F y)) x v a b z j =
      skyKod φ α Q (F x) (fderiv ℂ F x v) a b z j := by
  have hp : DifferentiableAt ℂ (fun y : MPt => (y, z)) (F x) :=
    (hasFDerivAt_prodMk_left (F x) z).differentiableAt
  have hd : DifferentiableAt ℂ (fun y => atlasCoord φ (Q y a b z) j) (F x) :=
    hq.fun_comp' (F x) hp
  have hDeriv : fderiv ℂ (fun y => atlasCoord φ (Q (F y) a b z) j) x =
      (fderiv ℂ (fun y => atlasCoord φ (Q y a b z) j) (F x)).comp (fderiv ℂ F x) :=
    (hd.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  unfold skyKod
  rw [hDeriv]
  rfl

private lemma ra_skyKod_transition {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q : MPt → Bool → Bool → RAAngular → ι × (Fin 5 → ℂ)}
    (hAtlas : IsHoloAtlas 5 U O φ) (hCont : IsHoloContact U O φ α c)
    {x : MPt} {a b : Bool} {z : RAAngular} {i₀ i : ι}
    (hChartAt : ∀ (j : ι), AtlasInChart O (Q x a b z) j →
      (∀ᶠ p in 𝓝 (x, z), AtlasInChart O (Q p.1 a b p.2) j) ∧
      ContDiffAt ℂ 2 (fun p : RAIncidence => atlasCoord φ (Q p.1 a b p.2) j) (x, z))
    (hi₀ : AtlasInChart O (Q x a b z) i₀) (hi : AtlasInChart O (Q x a b z) i)
    (v : MPt) :
    skyKod φ α Q x v a b z i =
      c i₀ i (atlasCoord φ (Q x a b z) i₀) * skyKod φ α Q x v a b z i₀ ∧
    c i₀ i (atlasCoord φ (Q x a b z) i₀) ≠ 0 := by
  let y₀ := atlasCoord φ (Q x a b z) i₀
  have hcoc : ∀ q : ι × (Fin 5 → ℂ), AtlasInChart O q i₀ → AtlasInChart O q i →
      atlasCoord φ q i₀ ∈ O i₀ i ∧ φ i₀ i (atlasCoord φ q i₀) = atlasCoord φ q i := by
    intro q hq₀ hqi
    have hback := hAtlas.2.2.2.2.1 q.1 i₀ hq₀
    have hinv := hAtlas.2.2.2.2.2.1 q.1 i₀ q.2 hq₀
    have htr := hAtlas.2.2.2.2.2.2.1 i₀ q.1 i (φ q.1 i₀ q.2) hback (by rwa [hinv])
    exact ⟨htr.1, by change φ i₀ i (φ q.1 i₀ q.2) = φ q.1 i q.2; rw [← htr.2, hinv]⟩
  have hy₀_ov : y₀ ∈ O i₀ i ∧ φ i₀ i y₀ = atlasCoord φ (Q x a b z) i :=
    hcoc (Q x a b z) hi₀ hi
  have hc_ne : c i₀ i y₀ ≠ 0 := by
    have hback := hAtlas.2.2.2.2.1 i₀ i hy₀_ov.1
    have h1 := hCont.1.2.2 i₀ i i₀ y₀ hy₀_ov.1 hback
    have hy₀_U : y₀ ∈ U i₀ := (hAtlas.2.1 i₀ i).2 hy₀_ov.1
    rw [hCont.1.2.1 i₀ y₀ hy₀_U] at h1
    intro hz
    rw [hz, mul_zero] at h1
    exact zero_ne_one h1
  have hcont_line : ContinuousAt (fun x' : MPt => (x', z)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hev₀ : ∀ᶠ x' in 𝓝 x, AtlasInChart O (Q x' a b z) i₀ :=
    hcont_line.tendsto.eventually (hChartAt i₀ hi₀).1
  have hev₁ : ∀ᶠ x' in 𝓝 x, AtlasInChart O (Q x' a b z) i :=
    hcont_line.tendsto.eventually (hChartAt i hi).1
  have hfun_eq : (fun x' => atlasCoord φ (Q x' a b z) i) =ᶠ[𝓝 x]
      (fun x' => φ i₀ i (atlasCoord φ (Q x' a b z) i₀)) := by
    filter_upwards [hev₀, hev₁] with x' hx₀ hx₁
    exact (hcoc (Q x' a b z) hx₀ hx₁).2.symm
  have hd₀ : DifferentiableAt ℂ (fun x' => atlasCoord φ (Q x' a b z) i₀) x :=
    DifferentiableAt.comp
      (g := fun p : RAIncidence => atlasCoord φ (Q p.1 a b p.2) i₀)
      (f := fun x' : MPt => (x', z)) x
      ((hChartAt i₀ hi₀).2.differentiableAt (by decide))
      (hasFDerivAt_prodMk_left x z).differentiableAt
  have hdφ : DifferentiableAt ℂ (φ i₀ i) y₀ :=
    (hAtlas.2.2.2.1 i₀ i).differentiableAt ((hAtlas.2.1 i₀ i).1.mem_nhds hy₀_ov.1)
  have hfd_comp : fderiv ℂ (fun x' => atlasCoord φ (Q x' a b z) i) x =
      (fderiv ℂ (φ i₀ i) y₀).comp (fderiv ℂ (fun x' => atlasCoord φ (Q x' a b z) i₀) x) := by
    rw [Filter.EventuallyEq.fderiv_eq hfun_eq]
    exact (hdφ.hasFDerivAt.comp x hd₀.hasFDerivAt).fderiv
  refine ⟨?_, hc_ne⟩
  unfold skyKod
  rw [hfd_comp, ← hy₀_ov.2]
  exact hCont.2.2.2.2 i₀ i y₀ hy₀_ov.1 _

private lemma ra_ray_sky_incidence_pullback {ι : Type} {U O φ α c}
    {Q : MPt → Bool → Bool → RAAngular → ι × (Fin 5 → ℂ)}
    {F : MPt → MPt} {W₀ : Set MPt}
    (hChart : T_4_3_sky_coord_chart) (hS : IsSkyIncidence U O φ α c Q)
    (hW₀_open : IsOpen W₀) (hF0_mem : F 0 ∈ W₀)
    (hW₀_hol : ∀ a b, IsAtlasHolOn O φ (W₀ ×ˢ Set.univ) (fun y : RAIncidence => Q y.1 a b y.2))
    (hW₀_sky : ∀ y ∈ W₀, IsSkyAt O φ α c Q y)
    (hW₀_chart : ∀ y ∈ W₀, ∀ (a b : Bool) (z : RAAngular) (j : ι),
      AtlasInChart O (Q y a b z) j →
      (∀ᶠ p in 𝓝 (y, z), AtlasInChart O (Q p.1 a b p.2) j) ∧
      ContDiffAt ℂ 2 (fun p : RAIncidence => atlasCoord φ (Q p.1 a b p.2) j) (y, z))
    (hF : AnalyticAt ℂ F 0) (hdet : (jacobian F 0).det ≠ 0) :
    IsSkyIncidence U O φ α c (fun x => Q (F x)) := by
  have _ := hChart
  have hFW : ∀ᶠ x in 𝓝 (0 : MPt), F x ∈ W₀ :=
    hF.continuousAt.tendsto.eventually (hW₀_open.mem_nhds hF0_mem)
  refine ⟨hS.1, hS.2.1, ?_, ?_⟩
  · refine ⟨{x | F x ∈ W₀ ∧ AnalyticAt ℂ F x}, Filter.inter_mem hFW hF.eventually_analyticAt, ?_⟩
    intro a b p hp
    obtain ⟨j, hj⟩ := hW₀_hol a b (F p.1, p.2) ⟨hp.1.1, mem_univ _⟩
    have hd := (ra_pbInc_deriv (p := p) hp.1.2.differentiableAt).differentiableAt
    exact ⟨j, hd.continuousAt.tendsto.eventually hj.1, hj.2.fun_comp' p hd⟩
  · filter_upwards [hFW, hF.eventually_analyticAt, ra_jacobian_unit_of_det hF hdet]
      with x hxW hFx hDx
    have hSky := hW₀_sky (F x) hxW
    have hCh := hW₀_chart (F x) hxW
    have hBij := ra_jacobian_bijective F x hDx
    have hKod a b z j (hj : AtlasInChart O (Q (F x) a b z) j) (v : MPt) :
        skyKod φ α (fun y => Q (F y)) x v a b z j =
          skyKod φ α Q (F x) (fderiv ℂ F x v) a b z j :=
      ra_pullback_skyKod hFx.differentiableAt ((hCh a b z j hj).2.differentiableAt (by decide)) v
    refine ⟨hSky.1, hSky.2.1, hSky.2.2.1, hSky.2.2.2.1, ?_, ?_, ?_⟩
    · intro v hv
      apply hBij.1
      rw [map_zero]
      apply hSky.2.2.2.2.1
      intro a b z j hj
      rw [← hKod a b z j hj v]
      exact hv a b z j hj
    · intro s hs
      obtain ⟨v, hv⟩ := hSky.2.2.2.2.2.1 s hs
      obtain ⟨u, hu⟩ := hBij.2 v
      exact ⟨u, fun a b z j hj => (hv a b z j hj).trans (by rw [hKod a b z j hj u, hu])⟩
    · intro a b z j hj y
      let q := fun p : RAIncidence => atlasCoord φ (Q p.1 a b p.2) j
      obtain ⟨⟨v, w⟩, hvw⟩ := hSky.2.2.2.2.2.2 a b z j hj y
      obtain ⟨u, hu⟩ := hBij.2 v
      refine ⟨(u, w), ?_⟩
      have hd : DifferentiableAt ℂ q (F x, z) := (hCh a b z j hj).2.differentiableAt (by decide)
      change fderiv ℂ (q ∘ ra_pbInc F) (x, z) (u, w) = y
      rw [(hd.hasFDerivAt.comp (x, z) (ra_pbInc_deriv hFx.differentiableAt)).fderiv]
      change fderiv ℂ q (F x, z) (fderiv ℂ F x u, w) = y
      rw [hu]
      exact hvw

private lemma ra_ray_frame_at_pullback {ι : Type} {O φ Q G H I Y T E A ιI ξ Hm} {F : MPt → MPt}
    {x : MPt} (hF : AnalyticAt ℂ F x)
    (hCharts : ∀ (a b : Bool) (z : RAAngular) (i : ι), AtlasInChart O (Q (F x) a b z) i →
      DifferentiableAt ℂ (fun p : RAIncidence => atlasCoord φ (Q p.1 a b p.2) i) (F x, z))
    (hR : IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm (F x)) :
    IsRayFrameAt O φ (fun y => Q (F y)) G H I Y T (fun y => E (F y))
      (rayPullbackConnection F A) (ιI ∘ F) (ξ ∘ F) (Hm ∘ F) x := by
  refine ⟨hR.1, hR.2.1.comp x hF.differentiableAt, fun l k =>
    ((hR.2.2.1 l k).comp x hF.differentiableAt).clm_comp hF.fderiv.differentiableAt, ?_⟩
  intro a b z i hi
  obtain ⟨he, hed, hiEval, hxEval, hhEval, hdq⟩ := hR.2.2.2 a b z i hi
  have hProd := ra_pbInc_deriv (p := (x, z)) hF.differentiableAt
  refine ⟨he, fun k => (hed k).fun_comp' (x, z) hProd.differentiableAt, hiEval, hxEval, hhEval, ?_⟩
  intro v w hKer k
  let q := fun p : RAIncidence => atlasCoord φ (Q p.1 a b p.2) i
  let e := fun p : RAIncidence => E p.1 k a b p.2 i
  have hQ := (hCharts a b z i hi).hasFDerivAt.comp (x, z) hProd
  change fderiv ℂ (q ∘ ra_pbInc F) (x, z) (v, w) = 0 at hKer
  rw [hQ.fderiv] at hKer
  change fderiv ℂ q (F x, z) (fderiv ℂ F x v, w) = 0 at hKer
  change fderiv ℂ (e ∘ ra_pbInc F) (x, z) (v, w) = _
  rw [((hed k).hasFDerivAt.comp (x, z) hProd).fderiv]
  exact hdq (fderiv ℂ F x v) w hKer k

private lemma ra_ray_regular_normal_pullback {Λ : ℂ} {F : MPt → MPt} {A : RARayConn}
    {ιI ξ : MPt → RARayVec} {Hm : MPt → RARayMat} {x : MPt}
    (hJ : IsUnit (jacobian F x).det)
    (hR : IsRegularNormalAt Λ A ιI ξ Hm (F x))
    (hθ : ∀ v, rayTheta (rayPullbackConnection F A) (ξ ∘ F) x v =
      rayTheta A ξ (F x) (fderiv ℂ F x v))
    (hK : ∀ v w, rayCurv (rayPullbackConnection F A) x v w =
      rayCurv A (F x) (fderiv ℂ F x v) (fderiv ℂ F x w)) :
    IsRegularNormalAt Λ (rayPullbackConnection F A) (ιI ∘ F) (ξ ∘ F) (Hm ∘ F) x := by
  let L := fderiv ℂ F x
  let J := jacobian F x
  have hJac (v : MPt) : J.mulVec v = L v := LinearMap.toMatrix'_mulVec _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v h
    rw [hθ, hθ] at h
    exact (ra_jacobian_bijective F x hJ).1 (hR.1 h)
  · intro v
    simpa only [hθ, Function.comp_apply] using hR.2.1 (L v)
  · intro v w
    rw [hK]
    exact hR.2.2.1 (L v) (L w)
  · intro w u
    obtain ⟨M, hM, hTrace⟩ := hR.2.2.2 (L w) (L u)
    refine ⟨J⁻¹ * M * J, ?_, ?_⟩
    · intro v
      have hConj : J * (J⁻¹ * M * J) = M * J := by
        rw [← Matrix.mul_assoc J (J⁻¹ * M) J, Matrix.mul_nonsing_inv_cancel_left _ _ hJ]
      rw [hθ, ← hJac, Matrix.mulVec_mulVec, hConj, ← Matrix.mulVec_mulVec, hJac]
      simpa only [hK, hθ, Function.comp_apply] using hM (L v)
    · rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mul, hTrace]

private lemma ra_rayObject_congr_Q {Λ : ℂ} {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q₁ Q₂ : MPt → Bool → Bool → RAAngular → ι × (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    (hQ : Q₁ =ᶠ[𝓝 (0 : MPt)] Q₂) :
    (IsRayObject Λ U O φ α c Q₁ G H I Y T → IsRayObject Λ U O φ α c Q₂ G H I Y T) ∧
    (∀ g, RayRecovers O φ Q₁ G H I Y T g → RayRecovers O φ Q₂ G H I Y T g) := by
  have hQ0 : Q₁ 0 = Q₂ 0 := hQ.self_of_nhds
  have hQ_ev : ∀ᶠ x in 𝓝 (0 : MPt), Q₁ =ᶠ[𝓝 x] Q₂ := eventually_eventually_nhds.mpr hQ
  have hKod_eq : ∀ x, Q₁ =ᶠ[𝓝 x] Q₂ → ∀ v a b z j,
      skyKod φ α Q₁ x v a b z j = skyKod φ α Q₂ x v a b z j := by
    intro x hx v a b z j
    unfold skyKod
    have hq_ev : (fun x' => atlasCoord φ (Q₁ x' a b z) j) =ᶠ[𝓝 x]
        (fun x' => atlasCoord φ (Q₂ x' a b z) j) :=
      hx.mono fun y hy => by dsimp only; rw [hy]
    rw [hx.self_of_nhds, Filter.EventuallyEq.fderiv_eq hq_ev]
  have hInc_eq : ∀ x, Q₁ =ᶠ[𝓝 x] Q₂ → ∀ a b z j,
      (fun p : RAIncidence => atlasCoord φ (Q₁ p.1 a b p.2) j) =ᶠ[𝓝 (x, z)]
      (fun p : RAIncidence => atlasCoord φ (Q₂ p.1 a b p.2) j) := by
    intro x hx a b z j
    have hp := continuousAt_fst.tendsto.eventually (show ∀ᶠ y in 𝓝 ((x, z) : RAIncidence).1, Q₁ y = Q₂ y from hx)
    filter_upwards [hp] with p hp'
    rw [hp']
  have hFrame_congr : ∀ E A ιI ξ Hm,
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q₁ G H I Y T E A ιI ξ Hm x) →
      ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q₂ G H I Y T E A ιI ξ Hm x := by
    intro E A ιI ξ Hm hF
    filter_upwards [hF, hQ_ev] with x hx hQx
    have hx0 : Q₁ x = Q₂ x := hQx.self_of_nhds
    refine ⟨fun k => by rw [← hx0]; exact hx.1 k, hx.2.1, hx.2.2.1, fun a b z i hi => ?_⟩
    have hi1 : AtlasInChart O (Q₁ x a b z) i := by rwa [hx0]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx.2.2.2 a b z i hi1
    refine ⟨h1, h2, by rwa [← hx0], by rwa [← hx0], by rwa [← hx0], ?_⟩
    intro v w hker k
    have hfd_eq := Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (hInc_eq x hQx a b z i)
    rw [← hfd_eq] at hker
    exact h6 v w hker k
  constructor
  · intro hS1
    obtain ⟨hData1, ⟨E, A, ιI, ξ, Hm, hRn1, hMark1⟩, hRul1, hRul2⟩ := hS1
    obtain ⟨⟨hAtlas, hCont, ⟨W, hW, hHol1⟩, hSky1⟩, hG, hH, hI, hAff, hII, hFib, hCent1, hTw1⟩ := hData1
    refine ⟨⟨⟨hAtlas, hCont, ?_, ?_⟩, hG, hH, hI, hAff, hII, hFib,
        by rwa [← hQ0], ?_⟩, ⟨E, A, ιI, ξ, Hm, ?_, hMark1⟩, ?_, ?_⟩
    · refine ⟨{x | x ∈ W ∧ Q₁ =ᶠ[𝓝 x] Q₂}, Filter.inter_mem hW hQ_ev, ?_⟩
      intro a b p hp
      obtain ⟨j, hj1, hj2⟩ := hHol1 a b p ⟨hp.1.1, mem_univ _⟩
      have hpe : (fun s : RAIncidence => Q₁ s.1 a b s.2) =ᶠ[𝓝 p]
          (fun s : RAIncidence => Q₂ s.1 a b s.2) := by
        have h1 := continuousAt_fst.tendsto.eventually hp.1.2
        filter_upwards [h1] with s hs; rw [hs]
      refine ⟨j, ?_, hj2.congr_of_eventuallyEq (hInc_eq p.1 hp.1.2 a b p.2 j).symm⟩
      filter_upwards [hj1, hpe] with s hs1 hs2
      rwa [← hs2]
    · filter_upwards [hSky1, hQ_ev] with x hx hQx
      have hx0 : Q₁ x = Q₂ x := hQx.self_of_nhds
      obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hx
      refine ⟨by rwa [← hx0], by rwa [← hx0], by rwa [← hx0], by rwa [← hx0], ?_, ?_, ?_⟩
      · intro v hv
        apply hs5 v
        intro a b z j hj
        rw [hKod_eq x hQx v a b z j]
        exact hv a b z j (by rwa [← hx0])
      · intro s hs
        obtain ⟨v, hv⟩ := hs6 s (by rwa [hx0])
        refine ⟨v, fun a b z j hj => ?_⟩
        rw [← hKod_eq x hQx v a b z j]
        exact hv a b z j (by rwa [hx0])
      · intro a b z j hj
        have hfd := Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (hInc_eq x hQx a b z j)
        rw [← hfd]
        exact hs7 a b z j (by rwa [hx0])
    · filter_upwards [hTw1, hQ] with x hx hQx
      rwa [← hQx]
    · filter_upwards [hFrame_congr E A ιI ξ Hm (hRn1.mono fun _ h => h.1), hRn1] with x hx1 hx2
      exact ⟨hx1, hx2.2⟩
    · intro b z₂
      obtain ⟨π, hπ, h⟩ := hRul1 b z₂
      refine ⟨π, hπ, fun a z₁ j hj => ?_⟩
      obtain ⟨lam, hl⟩ := h a z₁ j (by rwa [hQ0])
      exact ⟨lam, fun v => (hKod_eq 0 hQ v a b (z₁, z₂) j).symm.trans (hl v)⟩
    · intro a z₁
      obtain ⟨lam, hlam, h⟩ := hRul2 a z₁
      refine ⟨lam, hlam, fun b z₂ j hj => ?_⟩
      obtain ⟨π, hp⟩ := h b z₂ j (by rwa [hQ0])
      exact ⟨π, fun v => (hKod_eq 0 hQ v a b (z₁, z₂) j).symm.trans (hp v)⟩
  · intro g ⟨E, A, ιI, ξ, Hm, hFr, hg⟩
    exact ⟨E, A, ιI, ξ, Hm, hFrame_congr E A ιI ξ Hm hFr, hg⟩

private lemma ra_mark_of_normal {Λ : ℂ} {h : MetricField} {ρ : ℝ}
    (hNorm : IsMarkedNormalEinsteinOn Λ h ρ) : IsMarkedEinsteinGerm Λ h := by
  have h0 := hNorm.2.2 0 (Metric.mem_ball_self hNorm.1)
  refine ⟨h0.1, ?_, hNorm.2.1, ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hNorm.1)] with y hy
    exact (hNorm.2.2 y hy).2.2.1
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hNorm.1)] with y hy
    exact (hNorm.2.2 y hy).2.2.2.1

private lemma ra_shrink_admissible_normal_chart
    (hCan : T_4_2_ray_canonical)
    (hIncCore : T_4_2_sky_incidence_core)
    (hTBCore : T_4_2_tractor_bundle_core)
    (hNormCore : T_4_2_tractor_normal_core)
    (hFrCore : T_4_2_ray_frame_core)
    (hTwCore : T_4_2_ray_twist_section)
    (hRuCore : T_4_2_ray_rulings)
    (hSkyKod : T_4_2_sky_kodaira)
    (hRec : T_4_3_ray_recognition)
    (hPbObj : T_4_3_ray_object_pullback)
    (hPbFr : T_4_3_ray_frame_pullback)
    (hChart : T_4_3_sky_coord_chart)
    (hCmpFr : T_8_1_comparison_frame_pullback_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℂ} {κ : Type} (hκ : Fintype κ) {S₂ : RayTuple κ} (hS₂ : IsRayObjectT Λ S₂)
    {g₂ : MetricField} (hg₂ : RayRecoversT S₂ g₂)
    {hN₂ : MetricField} {ρ₀ : ℝ} {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hNC : IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₀ E₂ φ₂ ψ₂) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ₀ ∧ IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ := by
  classical
  rcases S₂ with ⟨U, O, φ, α, c, Q₂, G, H, I, Y, T⟩
  rcases hNC with ⟨hNorm₀, hRad₀, hφ_ana, hφ_0, hφ_d, hψ_ana, hψ_0, hψ_d, hψφ, hφψ, hball₀⟩
  have hMarkN : IsMarkedEinsteinGerm Λ hN₂ := ra_mark_of_normal hNorm₀
  let Q_N : MPt → Bool → Bool → RAAngular → κ × (Fin 5 → ℂ) := fun x => Q₂ (φ₂ x)
  let S_N : RayTuple κ := (U, O, φ, α, c, Q_N, G, H, I, Y, T)
  have hPbN := hPbObj Λ κ (U, O, φ, α, c, Q₂, G, H, I, Y, T) φ₂ hφ_ana hφ_0 hφ_d hS₂
  have hS_N : IsRayObjectT Λ S_N := hPbN.1
  have hRec_N : RayRecoversT S_N hN₂ := by
    obtain ⟨E, A, ιI, ξ, Hm, hF, hEq⟩ := hPbN.2 g₂ hg₂
    have hpb_eq : pullback φ₂ g₂ =ᶠ[𝓝 (0 : Point)] hN₂ :=
      (hball₀ 0 (Metric.mem_ball_self hNorm₀.1)).2.2.2.1
    exact ⟨E, A, ιI, ξ, Hm, hF, hpb_eq.symm.trans hEq⟩
  obtain ⟨F_can, γ, P, ρc, R, K, Tm, hHitData, hTrans, hCanTuple⟩ := hCan Λ hN₂ hMarkN
  have hR_pos : 0 < R := hHitData.1
  have h3R : 3 * R ≤ Tm := hHitData.2.1
  obtain ⟨hφ_hit, hCanRay⟩ := hCanTuple (Bool × Bool) (Equiv.refl _)
  let S_can : RayTuple (Bool × Bool) :=
    ((fun i => canonChart R i), (fun i j => hitOverlap F_can γ Tm R i j),
      hitTransition F_can γ Tm R (Equiv.refl _), hilbertForm hN₂ F_can (Equiv.refl _),
      hitContactScale F_can γ Tm (Equiv.refl _) (hitTransition F_can γ Tm R (Equiv.refl _)),
      skyFamily F_can γ Tm R (Equiv.refl _),
      tractorTransition F_can γ P Tm (Equiv.refl _) (hitTransition F_can γ Tm R (Equiv.refl _)),
      tractorChartForm, tractorI Λ, tractorY, tractorT (Equiv.refl _))
  have hS_can : IsRayObjectT Λ S_can := by
    have hWmem : {x : MPt | ‖x‖ < R / 5} ∈ 𝓝 (0 : MPt) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds
        (by show ‖(0 : MPt)‖ < R / 5; rw [norm_zero]; linarith)
    have h0 : ‖(0 : MPt)‖ < R / 5 := by rw [norm_zero]; linarith
    have hg0 : hN₂ 0 = metric := hMarkN.2.2.1
    have hFrx := hFrCore Λ hN₂ F_can γ P ρc R K Tm R Tm (Bool × Bool) (Equiv.refl _)
      (hitTransition F_can γ Tm R (Equiv.refl _)) hHitData hTrans hR_pos le_rfl h3R le_rfl hφ_hit
    have hTwx := hTwCore Λ hN₂ F_can γ P ρc R K Tm R Tm (Bool × Bool) (Equiv.refl _)
      (hitTransition F_can γ Tm R (Equiv.refl _)) hHitData hTrans hR_pos le_rfl h3R le_rfl hφ_hit
    obtain ⟨hB, hQF, hIs, hAff, -, hconst, -⟩ := hTBCore Λ hN₂ F_can γ P ρc R K Tm R Tm
      (Bool × Bool) (Equiv.refl _) (hitTransition F_can γ Tm R (Equiv.refl _))
      hHitData hTrans hR_pos le_rfl h3R le_rfl hφ_hit
    have hRux := hRuCore hN₂ F_can γ ρc R K Tm R Tm (Bool × Bool) (Equiv.refl _)
      (hitTransition F_can γ Tm R (Equiv.refl _)) hHitData hR_pos le_rfl h3R le_rfl hφ_hit hg0
    have hNx := hNormCore Λ hN₂ hMarkN
    dsimp only [IsRayObjectT, S_can]
    refine ⟨⟨hIncCore hN₂ F_can γ ρc R K Tm R Tm _ (Equiv.refl _) _ hHitData hR_pos le_rfl h3R le_rfl hφ_hit,
        hB, hQF, hIs, hAff, fun i y _ => (hconst i y).1, fun i y _ => (hconst i y).2,
        ⟨fun k => skyFrame F_can γ P Tm R (Equiv.refl _) (hitTransition F_can γ Tm R (Equiv.refl _)) 0 k,
          fun k => (hFrx 0 h0).1 k, fun a b z i hi => ((hFrx 0 h0).2.2.2 a b z i hi).1⟩, ?_⟩,
        ⟨skyFrame F_can γ P Tm R (Equiv.refl _) (hitTransition F_can γ Tm R (Equiv.refl _)),
          trConnCLM Λ hN₂, fun _ => trI Λ, fun _ => trX, fun y => trFormMatAt (hN₂ y), ?_, ?_⟩,
        hRux.1, hRux.2⟩
    · filter_upwards [hWmem] with x hx
      obtain ⟨hsec, hnz, hmul⟩ := hTwx x hx
      exact ⟨_, hsec, hnz, hmul⟩
    · filter_upwards [hWmem, hNx] with x hx hnx
      exact ⟨hFrx x hx, hnx.1⟩
    · exact hNx.self_of_nhds.2.trans hg0
  have hRadCan : IsRadialFrameOn hN₂ R F_can := hHitData.2.2.2.2.2.1
  have hE_eq_can : E₂ =ᶠ[𝓝 (0 : Point)] F_can := by
    have hNormR : IsMarkedNormalEinsteinOn Λ hN₂ (min ρ₀ R) :=
      ⟨lt_min hNorm₀.1 hR_pos, hNorm₀.2.1,
        fun x hx => hNorm₀.2.2 x (Metric.ball_subset_ball (min_le_left _ _) hx)⟩
    have hRad1 : IsRadialFrameOn hN₂ (min ρ₀ R) E₂ :=
      ⟨hRad₀.1, fun x hx => hRad₀.2 x (Metric.ball_subset_ball (min_le_left _ _) hx)⟩
    have hRad2 : IsRadialFrameOn hN₂ (min ρ₀ R) F_can :=
      ⟨hRadCan.1, fun x hx => hRadCan.2 x (Metric.ball_subset_ball (min_le_right _ _) hx)⟩
    exact ((hGen.1 Λ hN₂ hMarkN).2 hN₂ hN₂ (min ρ₀ R) (min ρ₀ R) E₂ F_can id id id id
      hNormR hRad1 hNormR hRad2
      analyticAt_id rfl (hasFDerivAt_id 0) (ra_pullback_id hN₂ 0)
      analyticAt_id rfl (hasFDerivAt_id 0) (ra_pullback_id hN₂ 0)
      analyticAt_id rfl (hasFDerivAt_id 0) (ra_pullback_id hN₂ 0)
      analyticAt_id rfl (hasFDerivAt_id 0) (ra_pullback_id hN₂ 0)).2.2.2
  obtain ⟨h_rec, hh_rec, hψ_rec_id⟩ :=
    (hRec Λ κ hκ S_N hS_N).2.1 hN₂ hRec_N (Bool × Bool) inferInstance S_can hS_can hCanRay
  rcases h_rec with ⟨ψ_rec, V_rec, V'_rec, f_rec, f'_rec, B_rec⟩
  have hData_N := hS_N.1
  obtain ⟨E_N, A_N, ιI_N, ξ_N, Hm_N, hRn_N, _⟩ := hS_N.2.1
  have hInc_N := hData_N.1
  have hTw_N := hData_N.2.2.2.2.2.2.2.2
  have hAtlas_N := hInc_N.1
  have hCont_N := hInc_N.2.1
  obtain ⟨W_N, hW_N_nhds, hHol_N⟩ := hInc_N.2.2.1
  have hSky_N := hInc_N.2.2.2
  have hChart_N := hChart κ U O φ α c Q_N hInc_N
  have hMetric_N : rayMetric A_N ξ_N Hm_N =ᶠ[𝓝 (0 : MPt)] hN₂ := by
    have hrec_fr : RayRecoversT S_N (rayMetric A_N ξ_N Hm_N) :=
      ⟨E_N, A_N, ιI_N, ξ_N, Hm_N, hRn_N.mono fun _ h => h.1, EventuallyEq.rfl⟩
    exact (hRec Λ κ hκ S_N hS_N).1.2 _ hN₂ hrec_fr hRec_N
  obtain ⟨E_c, A_c, ιI_c, ξ_c, Hm_c, hRn_c, _⟩ := hS_can.2.1
  let O_c := fun i j => hitOverlap F_can γ Tm R i j
  let φ_c := hitTransition F_can γ Tm R (Equiv.refl _)
  let α_c := hilbertForm hN₂ F_can (Equiv.refl _)
  let Q_c := skyFamily F_can γ Tm R (Equiv.refl _)
  let d_rec : κ → (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i j y =>
    if h : y ∈ V_rec i ∧ AtlasInChart O_c (f_rec (i, y)) j then
      Classical.choose (hh_rec.2.2.2.2.2.2.2.2.2.1 i y j h.1 h.2)
    else 1
  have hd_rec_spec : ∀ (i : κ) (j : Bool × Bool) (y : Fin 5 → ℂ),
      y ∈ V_rec i → AtlasInChart O_c (f_rec (i, y)) j →
      d_rec i j y ≠ 0 ∧ ∀ w,
        α_c j (atlasCoord φ_c (f_rec (i, y)) j)
          (fderiv ℂ (fun y' => atlasCoord φ_c (f_rec (i, y')) j) y w) =
        d_rec i j y * α i y w := by
    intro i j y hy hj
    have hspec := Classical.choose_spec (hh_rec.2.2.2.2.2.2.2.2.2.1 i y j hy hj)
    have hcond : y ∈ V_rec i ∧ AtlasInChart O_c (f_rec (i, y)) j := ⟨hy, hj⟩
    simpa only [d_rec, hcond, and_self, ↓reduceDIte] using hspec
  have hCmpAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (i : κ) (j : Bool × Bool),
      ∀ (a b : Bool) (z : RAAngular),
        AtlasInChart O (Q_N x a b z) i →
        atlasCoord φ (Q_N x a b z) i ∈ V_rec i →
        AtlasInChart O_c (f_rec (i, atlasCoord φ (Q_N x a b z) i)) j →
        ∃ (a' b' : Bool) (z' : RAAngular),
          AtlasSame O_c φ_c (f_rec (i, atlasCoord φ (Q_N x a b z) i)) (Q_c (ψ_rec x) a' b' z') ∧
          AtlasInChart O_c (Q_c (ψ_rec x) a' b' z') j ∧
          ∀ v : MPt,
            skyKod φ_c α_c Q_c (ψ_rec x) (fderiv ℂ ψ_rec x v) a' b' z' j =
              d_rec i j (atlasCoord φ (Q_N x a b z) i) * skyKod φ α Q_N x v a b z i := by
    have h1 : ∀ (i : κ) (j : Bool × Bool), ∀ᶠ x in 𝓝 (0 : MPt),
        ∀ (a b : Bool) (z : RAAngular),
          AtlasInChart O (Q_N x a b z) i →
          atlasCoord φ (Q_N x a b z) i ∈ V_rec i →
          AtlasInChart O_c (f_rec (i, atlasCoord φ (Q_N x a b z) i)) j →
          ∃ (a' b' : Bool) (z' : RAAngular),
            AtlasSame O_c φ_c (f_rec (i, atlasCoord φ (Q_N x a b z) i)) (Q_c (ψ_rec x) a' b' z') ∧
            AtlasInChart O_c (Q_c (ψ_rec x) a' b' z') j ∧
            ∀ v : MPt,
              skyKod φ_c α_c Q_c (ψ_rec x) (fderiv ℂ ψ_rec x v) a' b' z' j =
                d_rec i j (atlasCoord φ (Q_N x a b z) i) * skyKod φ α Q_N x v a b z i := by
      intro i j
      have hcf := hCmpFr.2 Λ κ (Bool × Bool)
        S_N S_can (ψ_rec, V_rec, V'_rec, f_rec, f'_rec, B_rec) hS_N hS_can hh_rec
        E_N A_N ιI_N ξ_N Hm_N E_c A_c ιI_c ξ_c Hm_c
        (hRn_N.mono fun _ h => h.1) (hRn_c.mono fun _ h => h.1) i j (d_rec i j)
        (fun y hy hj => hd_rec_spec i j y hy hj)
      filter_upwards [hcf] with x hx a b z hi hy hj
      obtain ⟨a', b', z', hs1, hs2, _, _, hs5⟩ := hx a b z hi hy hj
      exact ⟨a', b', z', hs1, hs2, hs5⟩
    exact eventually_all.mpr fun i => eventually_all.mpr fun j => h1 i j
  have hψ_rec_nhds : ∀ᶠ x in 𝓝 (0 : MPt), ψ_rec =ᶠ[𝓝 x] id :=
    eventually_eventually_nhds.mpr hψ_rec_id
  have hSkyMap_rec : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo O φ O_c φ_c V_rec f_rec (Q_N x a b z)
        (Q_c (ψ_rec x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)) :=
    hh_rec.2.2.2.2.2.2.2.2.2.2.1
  have hSky_can : ∀ᶠ x in 𝓝 (0 : MPt), IsSkyAt O_c φ_c α_c
      (hitContactScale F_can γ Tm (Equiv.refl _) φ_c) Q_c x := hS_can.1.1.2.2.2
  have hAll : ∀ᶠ x in 𝓝 (0 : MPt),
      x ∈ Metric.ball (0 : Point) ρ₀ ∧
      ‖x‖ < R / 5 ∧
      E₂ x = F_can x ∧
      x ∈ W_N ∧
      IsSkyAt O φ α c Q_N x ∧
      (∀ (a b : Bool) (z : RAAngular) (j : κ), AtlasInChart O (Q_N x a b z) j →
        (∀ᶠ p in 𝓝 (x, z), AtlasInChart O (Q_N p.1 a b p.2) j) ∧
        ContDiffAt ℂ 2 (fun p : RAIncidence => atlasCoord φ (Q_N p.1 a b p.2) j) (x, z)) ∧
      (IsRayFrameAt O φ Q_N G H I Y T E_N A_N ιI_N ξ_N Hm_N x ∧
        IsRegularNormalAt Λ A_N ιI_N ξ_N Hm_N x) ∧
      rayMetric A_N ξ_N Hm_N x = hN₂ x ∧
      (∃ t : Bool → Bool → RAAngular → κ → (Fin 6 → ℂ),
        IsSkyVecSection O φ G (Q_N x) 1 1 t ∧ SkyNowhereZero O (Q_N x) t ∧
        ∀ a b z i, AtlasInChart O (Q_N x a b z) i →
          ∃ u : ℂ, t a b z i = u • T i (atlasCoord φ (Q_N x a b z) i)) ∧
      IsSkyAt O_c φ_c α_c (hitContactScale F_can γ Tm (Equiv.refl _) φ_c) Q_c x ∧
      ψ_rec =ᶠ[𝓝 x] id ∧
      (∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
        AtlasMapsTo O φ O_c φ_c V_rec f_rec (Q_N x a b z)
          (Q_c (ψ_rec x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
      (∀ (i : κ) (j : Bool × Bool) (a b : Bool) (z : RAAngular),
        AtlasInChart O (Q_N x a b z) i →
        atlasCoord φ (Q_N x a b z) i ∈ V_rec i →
        AtlasInChart O_c (f_rec (i, atlasCoord φ (Q_N x a b z) i)) j →
        ∃ (a' b' : Bool) (z' : RAAngular),
          AtlasSame O_c φ_c (f_rec (i, atlasCoord φ (Q_N x a b z) i)) (Q_c (ψ_rec x) a' b' z') ∧
          AtlasInChart O_c (Q_c (ψ_rec x) a' b' z') j ∧
          ∀ v : MPt,
            skyKod φ_c α_c Q_c (ψ_rec x) (fderiv ℂ ψ_rec x v) a' b' z' j =
              d_rec i j (atlasCoord φ (Q_N x a b z) i) * skyKod φ α Q_N x v a b z i) := by
    have hR5 : ∀ᶠ x in 𝓝 (0 : MPt), ‖x‖ < R / 5 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds
        (by show ‖(0 : MPt)‖ < R / 5; rw [norm_zero]; linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hNorm₀.1),
      hR5, hE_eq_can, hW_N_nhds, hSky_N, hChart_N, hRn_N, hMetric_N, hTw_N,
      hSky_can, hψ_rec_nhds, hSkyMap_rec, hCmpAll]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hAll
  let ρ₂ : ℝ := min ρ₀ r₁
  have hρ₂_pos : 0 < ρ₂ := lt_min hNorm₀.1 hr₁_pos
  have hρ₂_le : ρ₂ ≤ ρ₀ := min_le_left _ _
  have hBall_sub : ∀ x ∈ Metric.ball (0 : Point) ρ₂, _ := fun x hx =>
    hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hx)
  refine ⟨ρ₂, hρ₂_pos, hρ₂_le, ⟨⟨hρ₂_pos, hNorm₀.2.1, fun x hx =>
      hNorm₀.2.2 x (Metric.ball_subset_ball hρ₂_le hx)⟩,
    ⟨hRad₀.1, fun x hx => hRad₀.2 x (Metric.ball_subset_ball hρ₂_le hx)⟩,
    hφ_ana, hφ_0, hφ_d, hψ_ana, hψ_0, hψ_d, hψφ, hφψ,
    fun x hx => hball₀ x (Metric.ball_subset_ball hρ₂_le hx)⟩, ?_⟩
  intro F A hF_ana hF_ball hF_inv hF_d
  let x₀ : Point := ψ₂ (F 0)
  have hx₀_ball : x₀ ∈ Metric.ball (0 : Point) ρ₂ := hF_ball
  have hx₀_ball0 : x₀ ∈ Metric.ball (0 : Point) ρ₀ := Metric.ball_subset_ball hρ₂_le hx₀_ball
  let F_N : Point → Point := fun y => ψ₂ (F y)
  have hψ₂_at_F0 : AnalyticAt ℂ ψ₂ (F 0) := by
    rw [← hF_inv]; exact (hball₀ x₀ hx₀_ball0).2.1
  have hFN_ana : AnalyticAt ℂ F_N 0 := hψ₂_at_F0.comp hF_ana
  have hFN_0 : F_N 0 = x₀ := rfl
  have hφψ_at_F0 : (fun w => φ₂ (ψ₂ w)) =ᶠ[𝓝 (F 0)] id := by
    have hleft : (fun z => ψ₂ (φ₂ z)) =ᶠ[𝓝 x₀] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball0] with z hz
      exact (hball₀ z hz).2.2.1
    have hri := ra_right_inv_of_left_inv (hball₀ x₀ hx₀_ball0).1 (hball₀ x₀ hx₀_ball0).2.1 hleft
    rwa [hF_inv] at hri
  have hF_eq_φFN : F =ᶠ[𝓝 (0 : Point)] (fun y => φ₂ (F_N y)) := by
    filter_upwards [hF_ana.continuousAt.tendsto.eventually hφψ_at_F0] with y hy
    exact hy.symm
  have hJψφ : jacobian ψ₂ (φ₂ x₀) * jacobian φ₂ x₀ = 1 := by
    have hleft : (fun z => ψ₂ (φ₂ z)) =ᶠ[𝓝 x₀] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball0] with z hz
      exact (hball₀ z hz).2.2.1
    rw [← ra_jacobian_comp (hball₀ x₀ hx₀_ball0).2.1.differentiableAt (hball₀ x₀ hx₀_ball0).1.differentiableAt]
    unfold jacobian
    rw [Filter.EventuallyEq.fderiv_eq hleft, fderiv_id]
    exact LinearMap.toMatrix'_id
  have hJF0 : jacobian F 0 =
      (jacobian φ₂ x₀ * E₂ x₀) * FullSpinGroup.vectorMatrix A := by
    unfold jacobian
    rw [hF_d.fderiv]
    exact ra_toMatrix'_toLin' _
  have hJFN0 : jacobian F_N 0 = E₂ x₀ * FullSpinGroup.vectorMatrix A := by
    rw [ra_jacobian_comp hψ₂_at_F0.differentiableAt hF_ana.differentiableAt, ← hF_inv, hJF0]
    calc
      jacobian ψ₂ (φ₂ x₀) * ((jacobian φ₂ x₀ * E₂ x₀) * FullSpinGroup.vectorMatrix A)
        = (jacobian ψ₂ (φ₂ x₀) * jacobian φ₂ x₀) * (E₂ x₀ * FullSpinGroup.vectorMatrix A) := by
          simp only [Matrix.mul_assoc]
      _ = E₂ x₀ * FullSpinGroup.vectorMatrix A := by rw [hJψφ, Matrix.one_mul]
  have hFN_orth : (jacobian F_N 0)ᵀ * hN₂ x₀ * jacobian F_N 0 = FixedTangent.metric := by
    rw [hJFN0, Matrix.transpose_mul]
    calc
      (FullSpinGroup.vectorMatrix A)ᵀ * (E₂ x₀)ᵀ * hN₂ x₀ *
          (E₂ x₀ * FullSpinGroup.vectorMatrix A)
        = (FullSpinGroup.vectorMatrix A)ᵀ * ((E₂ x₀)ᵀ * hN₂ x₀ * E₂ x₀) *
            FullSpinGroup.vectorMatrix A := by simp only [Matrix.mul_assoc]
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * FixedTangent.metric *
            FullSpinGroup.vectorMatrix A := by rw [(hRad₀.2 x₀ hx₀_ball0).2.1]
      _ = FixedTangent.metric := ra_vectorMatrix_orth A
  have hJFN0_det : (jacobian F_N 0).det ≠ 0 := ra_det_ne_zero_of_orth hFN_orth
  let W_ball : Set MPt := Metric.ball (0 : Point) ρ₂
  have hW_ball_open : IsOpen W_ball := Metric.isOpen_ball
  have hFN_ball : ∀ᶠ y in 𝓝 (0 : MPt), F_N y ∈ W_ball :=
    hFN_ana.continuousAt.tendsto.eventually (hW_ball_open.mem_nhds hx₀_ball)
  have hFN_inc : IsSkyIncidence U O φ α c (fun y => Q_N (F_N y)) :=
    ra_ray_sky_incidence_pullback hChart hInc_N hW_ball_open hx₀_ball
      (fun a b p hp => hHol_N a b p ⟨(hBall_sub p.1 hp.1).2.2.2.1, mem_univ _⟩)
      (fun y hy => (hBall_sub y hy).2.2.2.2.1)
      (fun y hy => (hBall_sub y hy).2.2.2.2.2.1)
      hFN_ana hJFN0_det
  have hFN_data : IsRayData Λ U O φ α c (fun y => Q_N (F_N y)) G H I Y T := by
    obtain ⟨_, hG, hH, hI, hAff, hII, hFib, _, _⟩ := id hData_N
    have hFr0 := (hBall_sub x₀ hx₀_ball).2.2.2.2.2.2.1.1
    refine ⟨hFN_inc, hG, hH, hI, hAff, hII, hFib,
      ⟨fun k => E_N x₀ k, hFr0.1, fun a b z i hi => (hFr0.2.2.2 a b z i hi).1⟩, ?_⟩
    filter_upwards [hFN_ball] with y hy
    exact (hBall_sub (F_N y) hy).2.2.2.2.2.2.2.2.1
  have hx₀_all := hBall_sub x₀ hx₀_ball
  have hx₀_R5 : ‖x₀‖ < R / 5 := hx₀_all.2.1
  have hx₀_E : E₂ x₀ = F_can x₀ := hx₀_all.2.2.1
  have hx₀_ch := hx₀_all.2.2.2.2.2.1
  have hx₀_skyC := hx₀_all.2.2.2.2.2.2.2.2.2.1
  have hx₀_ψeq : ψ_rec =ᶠ[𝓝 x₀] id := hx₀_all.2.2.2.2.2.2.2.2.2.2.1
  have hx₀_ψ0 : ψ_rec x₀ = x₀ := hx₀_ψeq.self_of_nhds
  have hx₀_dψ : fderiv ℂ ψ_rec x₀ = ContinuousLinearMap.id ℂ MPt := by
    rw [Filter.EventuallyEq.fderiv_eq hx₀_ψeq, fderiv_id]
  obtain ⟨r₁, r₂, hr_map⟩ := hx₀_all.2.2.2.2.2.2.2.2.2.2.2.1
  have hx₀_cmp := hx₀_all.2.2.2.2.2.2.2.2.2.2.2.2
  have hKod_formula : ∀ (a b : Bool) (z : RAAngular) (i : κ),
      AtlasInChart O (Q_N x₀ a b z) i →
      ∃ s : ℂ, ∀ v : MPt,
        skyKod φ α (fun y => Q_N (F_N y)) 0 v a b z i =
          s * rayKodModel
            (FullSpinGroup.spinorAction A.1⁻¹ (p1Spinor (r₁ a z.1).1 (r₁ a z.1).2))
            (FullSpinGroup.spinorAction A.2⁻¹ (p1Spinor (r₂ b z.2).1 (r₂ b z.2).2)) v := by
    intro a b z i hi
    obtain ⟨p₀, hp₀_same, hp₀_V, hp₀_img⟩ := hr_map a b z
    let i₀ := p₀.1
    let y₀ := p₀.2
    have hi₀ : AtlasInChart O (Q_N x₀ a b z) i₀ := hp₀_same.1
    have hy₀_eq : atlasCoord φ (Q_N x₀ a b z) i₀ = y₀ := hp₀_same.2
    have hAtC : IsHoloAtlas 5 (fun i => canonChart R i) O_c φ_c := hS_can.1.1.1
    have hj_in : AtlasInChart O_c (f_rec (i₀, y₀)) (f_rec (i₀, y₀)).1 := by
      have h1 := hp₀_img.1
      have hU := (hAtC.2.1 (f_rec (i₀, y₀)).1 _).2 h1
      change (f_rec (i₀, y₀)).2 ∈ O_c (f_rec (i₀, y₀)).1 (f_rec (i₀, y₀)).1
      rw [(hAtC.2.2.1 _).1]
      exact hU
    let j := (f_rec (i₀, y₀)).1
    obtain ⟨a', b', z', hsame', hin', hkod'⟩ :=
      hx₀_cmp i₀ j a b z hi₀ (by rw [hy₀_eq]; exact hp₀_V) (by rw [hy₀_eq]; exact hj_in)
    rw [hy₀_eq] at hsame'
    have hp1p1 : P1P1Same a' b' z' (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2) := by
      have hsame_symm : AtlasSame O_c φ_c (Q_c (ψ_rec x₀) a' b' z') (f_rec (i₀, y₀)) := by
        have h1 : (f_rec (i₀, y₀)).2 ∈ O_c (f_rec (i₀, y₀)).1 (Q_c (ψ_rec x₀) a' b' z').1 := hsame'.1
        have h2 : φ_c (f_rec (i₀, y₀)).1 (Q_c (ψ_rec x₀) a' b' z').1 (f_rec (i₀, y₀)).2 =
            (Q_c (ψ_rec x₀) a' b' z').2 := hsame'.2
        have hb := hAtC.2.2.2.2.1 _ _ h1
        rw [h2] at hb
        exact ⟨hb, by rw [← h2]; exact hAtC.2.2.2.2.2.1 _ _ _ h1⟩
      have htr : AtlasSame O_c φ_c (Q_c (ψ_rec x₀) a' b' z')
          (Q_c (ψ_rec x₀) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)) := by
        have h1 := hAtC.2.2.2.2.2.2.1 _ _ _ _ hsame_symm.1
          (by rw [hsame_symm.2]; exact hp₀_img.1)
        exact ⟨h1.1, by rw [← h1.2, hsame_symm.2]; exact hp₀_img.2⟩
      rw [hx₀_ψ0] at htr
      exact hx₀_skyC.2.1.1 _ _ _ _ _ _ htr
    obtain ⟨s₁, _, hs₁⟩ := ra_p1Spinor_of_p1Same hp1p1.1
    obtain ⟨s₂, _, hs₂⟩ := ra_p1Spinor_of_p1Same hp1p1.2
    have htr_c := ra_skyKod_transition hAtlas_N hCont_N (fun j' hj' => hx₀_ch a b z j' hj') hi₀ hi
    have hd_ne : d_rec i₀ j y₀ ≠ 0 := (hd_rec_spec i₀ j y₀ hp₀_V hj_in).1
    let sc : ℂ :=
      c i₀ i y₀ * (d_rec i₀ j y₀)⁻¹ *
        skyTwist F_can γ Tm R (Equiv.refl _) φ_c x₀ a' b' z' j * (s₁ * s₂)
    refine ⟨sc, fun v => ?_⟩
    have hDFN_v : fderiv ℂ F_N 0 v = (E₂ x₀).mulVec (FullSpinGroup.vectorAction A v) := by
      have hL : fderiv ℂ F_N 0 v = (jacobian F_N 0).mulVec v :=
        (LinearMap.toMatrix'_mulVec (fderiv ℂ F_N 0).toLinearMap v).symm
      rw [hL, hJFN0, ← Matrix.mulVec_mulVec]
      rfl
    have hstep1 : skyKod φ α (fun y => Q_N (F_N y)) 0 v a b z i =
        skyKod φ α Q_N x₀ ((E₂ x₀).mulVec (FullSpinGroup.vectorAction A v)) a b z i := by
      rw [ra_pullback_skyKod hFN_ana.differentiableAt
        ((hx₀_ch a b z i hi).2.differentiableAt (by decide)) v, hFN_0, hDFN_v]
    have hstep2 : skyKod φ α Q_N x₀ ((E₂ x₀).mulVec (FullSpinGroup.vectorAction A v)) a b z i =
        c i₀ i y₀ * skyKod φ α Q_N x₀ ((E₂ x₀).mulVec (FullSpinGroup.vectorAction A v)) a b z i₀ := by
      simpa only [hy₀_eq] using (htr_c ((E₂ x₀).mulVec (FullSpinGroup.vectorAction A v))).1
    have hstep3 : skyKod φ α Q_N x₀ ((E₂ x₀).mulVec (FullSpinGroup.vectorAction A v)) a b z i₀ =
        (d_rec i₀ j y₀)⁻¹ *
          skyKod φ_c α_c Q_c x₀ ((E₂ x₀).mulVec (FullSpinGroup.vectorAction A v)) a' b' z' j := by
      have hk := hkod' ((E₂ x₀).mulVec (FullSpinGroup.vectorAction A v))
      rw [hx₀_ψ0, hx₀_dψ, ContinuousLinearMap.id_apply, hy₀_eq] at hk
      rw [hk, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
    have hstep4 : skyKod φ_c α_c Q_c x₀ ((E₂ x₀).mulVec (FullSpinGroup.vectorAction A v)) a' b' z' j =
        skyTwist F_can γ Tm R (Equiv.refl _) φ_c x₀ a' b' z' j *
          metricPair FixedTangent.metric (nullDir (a', b') z') (FullSpinGroup.vectorAction A v) := by
      have hsk := hSkyKod hN₂ F_can γ ρc R K Tm R Tm (Bool × Bool) (Equiv.refl _) φ_c
        hHitData hR_pos le_rfl h3R le_rfl hφ_hit x₀ hx₀_R5
        ((E₂ x₀).mulVec (FullSpinGroup.vectorAction A v)) a' b' z' j (by rwa [← hx₀_ψ0])
      rw [hsk, ← hx₀_E, ra_metricPair_mulVec, (hRad₀.2 x₀ hx₀_ball0).2.1]
    have hstep5 : metricPair FixedTangent.metric (nullDir (a', b') z')
        (FullSpinGroup.vectorAction A v) =
        (s₁ * s₂) * rayKodModel
          (FullSpinGroup.spinorAction A.1⁻¹ (p1Spinor (r₁ a z.1).1 (r₁ a z.1).2))
          (FullSpinGroup.spinorAction A.2⁻¹ (p1Spinor (r₂ b z.2).1 (r₂ b z.2).2)) v := by
      rw [ra_metricPair_vectorAction A]
      have hnd : nullDir (a', b') z' =
          (s₁ * s₂) • spinCovector (p1Spinor (r₁ a z.1).1 (r₁ a z.1).2)
            (p1Spinor (r₂ b z.2).1 (r₂ b z.2).2) := by
        funext p
        simp only [nullDir, spinCovector, Pi.smul_apply, smul_eq_mul, hs₁, hs₂]
        ring
      rw [hnd, map_smul, FullSpinGroup.vectorAction_product_coordinates]
      unfold metricPair
      rw [smul_dotProduct, smul_eq_mul]
      change (s₁ * s₂) * metricPair FixedTangent.metric
        (spinCovector (FullSpinGroup.spinorAction A.1⁻¹ (p1Spinor (r₁ a z.1).1 (r₁ a z.1).2))
          (FullSpinGroup.spinorAction A.2⁻¹ (p1Spinor (r₂ b z.2).1 (r₂ b z.2).2))) v = _
      rw [ra_metricPair_nullDir_eq_rayKodModel]
    rw [hstep1, hstep2, hstep3, hstep4, hstep5]
    simp only [sc]
    ring
  have hS_FN : IsRayObjectT Λ (rayBasePullback F_N (U, O, φ, α, c, Q_N, G, H, I, Y, T)) := by
    change IsRayObject Λ U O φ α c (fun y => Q_N (F_N y)) G H I Y T
    refine ⟨hFN_data, ?_, ?_, ?_⟩
    · refine ⟨fun y => E_N (F_N y), rayPullbackConnection F_N A_N, ιI_N ∘ F_N, ξ_N ∘ F_N,
        Hm_N ∘ F_N, ?_, ?_⟩
      · filter_upwards [hFN_ball, hFN_ana.eventually_analyticAt,
          ra_jacobian_unit_of_det hFN_ana hJFN0_det] with y hyB hFy hJy
        have hRy := (hBall_sub (F_N y) hyB).2.2.2.2.2.2.1
        have hCy := (hBall_sub (F_N y) hyB).2.2.2.2.2.1
        have h := hPbFr F_N A_N ξ_N Hm_N y hFy hRy.1.2.2.1 hRy.1.2.1
        exact ⟨ra_ray_frame_at_pullback hFy
            (fun a b z i hi => (hCy a b z i hi).2.differentiableAt (by decide)) hRy.1,
          ra_ray_regular_normal_pullback hJy hRy.2 h.2.1 h.2.2.1⟩
      · have hR0 := (hBall_sub x₀ hx₀_ball).2.2.2.2.2.2.1.1
        have hM0 := (hBall_sub x₀ hx₀_ball).2.2.2.2.2.2.2.1
        rw [← (hPbFr F_N A_N ξ_N Hm_N 0 hFN_ana hR0.2.2.1 hR0.2.1).2.2.2]
        unfold pullback
        rw [hFN_0, hM0]
        exact hFN_orth
    · intro b z₂
      refine ⟨FullSpinGroup.spinorAction A.2⁻¹ (p1Spinor (r₂ b z₂).1 (r₂ b z₂).2), ?_, ?_⟩
      · intro hz
        exact ra_p1Spinor_ne_zero _ _ ((FullSpinGroup.spinorAction A.2⁻¹).injective
          (hz.trans (map_zero _).symm))
      · intro a z₁ i hi
        obtain ⟨s, hs⟩ := hKod_formula a b (z₁, z₂) i hi
        refine ⟨s • FullSpinGroup.spinorAction A.1⁻¹ (p1Spinor (r₁ a z₁).1 (r₁ a z₁).2), fun v => ?_⟩
        rw [hs v, ra_rayKodModel_smul_left]
    · intro a z₁
      refine ⟨FullSpinGroup.spinorAction A.1⁻¹ (p1Spinor (r₁ a z₁).1 (r₁ a z₁).2), ?_, ?_⟩
      · intro hz
        exact ra_p1Spinor_ne_zero _ _ ((FullSpinGroup.spinorAction A.1⁻¹).injective
          (hz.trans (map_zero _).symm))
      · intro b z₂ i hi
        obtain ⟨s, hs⟩ := hKod_formula a b (z₁, z₂) i hi
        refine ⟨s • FullSpinGroup.spinorAction A.2⁻¹ (p1Spinor (r₂ b z₂).1 (r₂ b z₂).2), fun v => ?_⟩
        rw [hs v, ra_rayKodModel_smul_right]
  have hRec_FN : RayRecoversT (rayBasePullback F_N (U, O, φ, α, c, Q_N, G, H, I, Y, T))
      (pullback F g₂) := by
    change RayRecovers O φ (fun y => Q_N (F_N y)) G H I Y T (pullback F g₂)
    refine ⟨fun y => E_N (F_N y), rayPullbackConnection F_N A_N, ιI_N ∘ F_N, ξ_N ∘ F_N,
      Hm_N ∘ F_N, ?_, ?_⟩
    · filter_upwards [hFN_ball, hFN_ana.eventually_analyticAt] with y hyB hFy
      have hRy := (hBall_sub (F_N y) hyB).2.2.2.2.2.2.1.1
      have hCy := (hBall_sub (F_N y) hyB).2.2.2.2.2.1
      exact ra_ray_frame_at_pullback hFy
        (fun a b z i hi => (hCy a b z i hi).2.differentiableAt (by decide)) hRy
    · have hF_eq_ev : ∀ᶠ y in 𝓝 (0 : Point), F =ᶠ[𝓝 y] (fun w => φ₂ (F_N w)) :=
        eventually_eventually_nhds.mpr hF_eq_φFN
      filter_upwards [hFN_ball, hFN_ana.eventually_analyticAt, hF_eq_ev] with y hyB hFy hFeq
      have hRy := (hBall_sub (F_N y) hyB).2.2.2.2.2.2.1.1
      have hMy := (hBall_sub (F_N y) hyB).2.2.2.2.2.2.2.1
      have hφy := hball₀ (F_N y) (Metric.ball_subset_ball hρ₂_le hyB)
      have h1 := (hPbFr F_N A_N ξ_N Hm_N y hFy hRy.2.2.1 hRy.2.1).2.2.2
      rw [← h1]
      have hpb_eq : pullback F g₂ y = pullback (fun w => φ₂ (F_N w)) g₂ y := by
        unfold pullback jacobian
        rw [hFeq.self_of_nhds, Filter.EventuallyEq.fderiv_eq hFeq]
      rw [hpb_eq, ra_pullback_comp hφy.1.differentiableAt hFy.differentiableAt]
      change (jacobian F_N y)ᵀ * pullback φ₂ g₂ (F_N y) * jacobian F_N y =
        (jacobian F_N y)ᵀ * rayMetric A_N ξ_N Hm_N (F_N y) * jacobian F_N y
      rw [hφy.2.2.2.1.self_of_nhds, hMy]
  have hQ_congr : (fun y => Q_N (F_N y)) =ᶠ[𝓝 (0 : MPt)] (fun y => Q₂ (F y)) := by
    filter_upwards [hF_eq_φFN] with y hy
    change Q₂ (φ₂ (F_N y)) = Q₂ (F y)
    rw [← hy]
  have hTransfer := ra_rayObject_congr_Q (Λ := Λ) (U := U) (O := O) (φ := φ) (α := α) (c := c)
    (G := G) (H := H) (I := I) (Y := Y) (T := T) hQ_congr
  exact ⟨hTransfer.1 hS_FN, hTransfer.2 (pullback F g₂) hRec_FN⟩


/-! ### Part 2b: Structural Equivalences with `rayBasePullback`, Tube Lemma, and Identity Ray Hom -/

private lemma ra_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private lemma ra_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private lemma ra_physComp_iff_pb {ι κ : Type}
    (S₁ : RayTuple ι) (S₂ : RayTuple κ)
    (ρ' : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h : RayHom ι κ) (A : FullSpinGroup.Spin) :
    IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ h A ↔
      (AnalyticAt ℂ h.1 0 ∧
        ψ₂ (h.1 0) ∈ Metric.ball (0 : Point) ρ' ∧
        φ₂ (ψ₂ (h.1 0)) = h.1 0 ∧
        HasFDerivAt h.1
          (Matrix.toLin' ((jacobian φ₂ (ψ₂ (h.1 0)) * E₂ (ψ₂ (h.1 0))) *
            FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) ∧
      IsRayComparisonT S₁ (rayBasePullback h.1 S₂)
        (id, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2) := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂', α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨⟨h1, h2, h3, h4⟩,
      analyticAt_id, rfl, hasFDerivAt_id 0,
      h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, _, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

private lemma ra_rayFrameAt_congr_Q {ι : Type}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {Q₁ Q₂ : MPt → Bool → Bool → RAAngular → ι × (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {E : MPt → Fin 6 → Bool → Bool → RAAngular → ι → (Fin 6 → ℂ)}
    {A : RARayConn} {ιI ξ : MPt → RARayVec} {Hm : MPt → RARayMat} {x₀ : MPt}
    (hQ : Q₁ =ᶠ[𝓝 x₀] Q₂)
    (hFr : ∀ᶠ x in 𝓝 x₀, IsRayFrameAt O φ Q₁ G H I Y T E A ιI ξ Hm x) :
    ∀ᶠ x in 𝓝 x₀, IsRayFrameAt O φ Q₂ G H I Y T E A ιI ξ Hm x := by
  have hQ_ev : ∀ᶠ x in 𝓝 x₀, Q₁ =ᶠ[𝓝 x] Q₂ := eventually_eventually_nhds.mpr hQ
  filter_upwards [hFr, hQ_ev] with x hx hQx
  have hx0 : Q₁ x = Q₂ x := hQx.self_of_nhds
  refine ⟨fun k => by rw [← hx0]; exact hx.1 k, hx.2.1, hx.2.2.1, fun a b z i hi => ?_⟩
  have hi1 : AtlasInChart O (Q₁ x a b z) i := by rwa [hx0]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx.2.2.2 a b z i hi1
  refine ⟨h1, h2, by rwa [← hx0], by rwa [← hx0], by rwa [← hx0], ?_⟩
  intro v w hker k
  have hInc : (fun p : RAIncidence => atlasCoord φ (Q₁ p.1 a b p.2) i) =ᶠ[𝓝 (x, z)]
      (fun p : RAIncidence => atlasCoord φ (Q₂ p.1 a b p.2) i) := by
    have hp := continuousAt_fst.tendsto.eventually (show ∀ᶠ y in 𝓝 ((x, z) : RAIncidence).1, Q₁ y = Q₂ y from hQx)
    filter_upwards [hp] with p hp'; rw [hp']
  rw [← Filter.EventuallyEq.fderiv_eq hInc] at hker
  exact h6 v w hker k

private lemma ra_det_of_physBase {Λ : ℂ} {g₂ hN₂ : MetricField} {ρ₂ : ℝ}
    {E₂ : Point → Matrix Index Index ℂ} {φ₂ ψ₂ : Point → Point}
    (hNC : IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    {F : Point → Point} {A : FullSpinGroup.Spin}
    (hball : ψ₂ (F 0) ∈ Metric.ball (0 : Point) ρ₂)
    (hDF : HasFDerivAt F
      (Matrix.toLin' ((jacobian φ₂ (ψ₂ (F 0)) * E₂ (ψ₂ (F 0))) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) :
    (jacobian F 0).det ≠ 0 := by
  let x₀ := ψ₂ (F 0)
  have hbx := hNC.2.2.2.2.2.2.2.2.2.2 x₀ hball
  have hJψφ : jacobian ψ₂ (φ₂ x₀) * jacobian φ₂ x₀ = 1 := by
    have hleft : (fun z => ψ₂ (φ₂ z)) =ᶠ[𝓝 x₀] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
      exact (hNC.2.2.2.2.2.2.2.2.2.2 z hz).2.2.1
    rw [← ra_jacobian_comp hbx.2.1.differentiableAt hbx.1.differentiableAt]
    unfold jacobian
    rw [Filter.EventuallyEq.fderiv_eq hleft, fderiv_id]
    exact LinearMap.toMatrix'_id
  have hdetφ : (jacobian φ₂ x₀).det ≠ 0 := by
    intro hz
    have h1 := congrArg Matrix.det hJψφ
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdetE : (E₂ x₀).det ≠ 0 := ra_det_ne_zero_of_orth (hNC.2.1.2 x₀ hball).2.1
  have hdetA : (FullSpinGroup.vectorMatrix A).det ≠ 0 :=
    ra_det_ne_zero_of_orth (ra_vectorMatrix_orth A)
  have hJF : jacobian F 0 = (jacobian φ₂ x₀ * E₂ x₀) * FullSpinGroup.vectorMatrix A := by
    unfold jacobian
    rw [hDF.fderiv]
    exact ra_toMatrix'_toLin' _
  rw [hJF, Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hdetφ hdetE) hdetA

private lemma ra_contactDualAt_iff_pb (hOsg : T_holo_osgood)
    (hPbFr : T_4_3_ray_frame_pullback) (hChart : T_4_3_sky_coord_chart)
    {Λ : ℂ} {κ : Type} {S₂ : RayTuple κ} {F : Point → Point}
    {V₂ : κ → Set (Fin 5 → ℂ)} {Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    (hF : AnalyticAt ℂ F 0) (hdet : (jacobian F 0).det ≠ 0)
    (hS₂_pb : IsRayObjectT Λ (rayBasePullback F S₂)) :
    IsContactDualTranslationAt S₂ (F 0) V₂ Tcal₂ ↔
      IsContactDualTranslation (rayBasePullback F S₂) V₂ Tcal₂ := by
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  obtain ⟨G, hG, hGF0, hGF, hFG⟩ := ra_local_inverse_analytic hOsg hF hdet
  have hCh_pb := hChart κ U₂ O₂ φ₂ α₂ c₂ (fun x => Q₂ (F x)) hS₂_pb.1.1
  have hGF_ev : ∀ᶠ x in 𝓝 (0 : Point), (fun w => G (F w)) =ᶠ[𝓝 x] id :=
    eventually_eventually_nhds.mpr hGF
  have hFG_ev : ∀ᶠ y in 𝓝 (F 0), (fun w => F (G w)) =ᶠ[𝓝 y] id :=
    eventually_eventually_nhds.mpr hFG
  have htendG : Tendsto G (𝓝 (F 0)) (𝓝 (0 : Point)) := by
    simpa only [hGF0] using hG.continuousAt.tendsto
  have htendF : Tendsto F (𝓝 (0 : Point)) (𝓝 (F 0)) := hF.continuousAt.tendsto
  have hCh_Q₂ : ∀ᶠ y in 𝓝 (F 0), ∀ (a b : Bool) (z : RAAngular) (j : κ),
      AtlasInChart O₂ (Q₂ y a b z) j →
      DifferentiableAt ℂ (fun p : RAIncidence => atlasCoord φ₂ (Q₂ p.1 a b p.2) j) (y, z) := by
    filter_upwards [htendG.eventually hCh_pb, hG.eventually_analyticAt, hFG_ev] with y hyCh hGy hFGy
    intro a b z j hj
    have hy0 : F (G y) = y := hFGy.self_of_nhds
    have hpb_d : DifferentiableAt ℂ
        (fun p : RAIncidence => atlasCoord φ₂ (Q₂ (F p.1) a b p.2) j) (G y, z) :=
      ((hyCh a b z j (by rwa [hy0])).2.differentiableAt (by decide))
    have hcomp := hpb_d.comp (y, z) (ra_pbInc_deriv hGy.differentiableAt).differentiableAt
    have heq : (fun p : RAIncidence => atlasCoord φ₂ (Q₂ (F (G p.1)) a b p.2) j) =ᶠ[𝓝 (y, z)]
        (fun p : RAIncidence => atlasCoord φ₂ (Q₂ p.1 a b p.2) j) := by
      have hp := continuousAt_fst.tendsto.eventually
        (show ∀ᶠ w in 𝓝 ((y, z) : RAIncidence).1, F (G w) = w from hFGy)
      filter_upwards [hp] with p hp'; rw [hp']
    exact hcomp.congr_of_eventuallyEq heq.symm
  constructor
  · rintro ⟨hNb, hR, hPair⟩
    refine ⟨hNb, hR, ?_⟩
    intro E A ιI ξ Hm hFr
    have hFr_G : ∀ᶠ y in 𝓝 (F 0),
        IsRayFrameAt O₂ φ₂ (fun w => Q₂ (F (G w))) G₂ H₂ I₂ Y₂ T₂
          (fun y => E (G y)) (rayPullbackConnection G A) (ιI ∘ G) (ξ ∘ G) (Hm ∘ G) y := by
      filter_upwards [htendG.eventually hFr, htendG.eventually hCh_pb,
        hG.eventually_analyticAt] with y hyFr hyCh hGy
      exact ra_ray_frame_at_pullback hGy
        (fun a b z i hi => (hyCh a b z i hi).2.differentiableAt (by decide)) hyFr
    have hFr_Q₂ : ∀ᶠ y in 𝓝 (F 0),
        IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂
          (fun y => E (G y)) (rayPullbackConnection G A) (ιI ∘ G) (ξ ∘ G) (Hm ∘ G) y :=
      ra_rayFrameAt_congr_Q (hFG.mono fun y hy => by
        have hy' : F (G y) = y := hy
        change Q₂ (F (G y)) = Q₂ y
        rw [hy']) hFr_G
    have hP := hPair _ _ _ _ _ hFr_Q₂
    filter_upwards [htendF.eventually hP, htendF.eventually hG.eventually_analyticAt,
      htendF.eventually hCh_Q₂, hF.eventually_analyticAt, hFr, hGF_ev] with x hxP hGx hChx hFx hFrx hGFx
    have hxGF : G (F x) = x := hGFx.self_of_nhds
    have hDFG : ∀ v, fderiv ℂ G (F x) (fderiv ℂ F x v) = v := fun v => by
      have hc := ((hGx.differentiableAt.hasFDerivAt.comp x hFx.differentiableAt.hasFDerivAt).fderiv).symm
      have hGFx' : (G ∘ F) =ᶠ[𝓝 x] id := hGFx
      change ((fderiv ℂ G (F x)).comp (fderiv ℂ F x)) v = v
      rw [hc, Filter.EventuallyEq.fderiv_eq hGFx', fderiv_id, ContinuousLinearMap.id_apply]
    intro a b z i hi hV v
    have h1 := hxP a b z i hi hV (fderiv ℂ F x v)
    have hθ := (hPbFr G A ξ Hm (F x) hGx (by rw [hxGF]; exact hFrx.2.2.1)
      (by rw [hxGF]; exact hFrx.2.1)).2.1 (fderiv ℂ F x v)
    have hθ' : rayTheta (rayPullbackConnection G A) (ξ ∘ G) (F x) (fderiv ℂ F x v) =
        rayTheta A ξ x v := by
      rw [hθ, hxGF, hDFG v]
    have hkod : skyKod φ₂ α₂ Q₂ (F x) (fderiv ℂ F x v) a b z i =
        skyKod φ₂ α₂ (fun w => Q₂ (F w)) x v a b z i :=
      (ra_pullback_skyKod hFx.differentiableAt (hChx a b z i hi) v).symm
    simpa only [hxGF, hθ', hkod] using h1
  · rintro ⟨hNb, hR, hPair⟩
    refine ⟨hNb, hR, ?_⟩
    intro E A ιI ξ Hm hFr
    have hFr_F : ∀ᶠ x in 𝓝 (0 : Point),
        IsRayFrameAt O₂ φ₂ (fun w => Q₂ (F w)) G₂ H₂ I₂ Y₂ T₂
          (fun x => E (F x)) (rayPullbackConnection F A) (ιI ∘ F) (ξ ∘ F) (Hm ∘ F) x := by
      filter_upwards [htendF.eventually hFr, htendF.eventually hCh_Q₂,
        hF.eventually_analyticAt] with x hxFr hxCh hFx
      exact ra_ray_frame_at_pullback hFx hxCh hxFr
    have hP := hPair _ _ _ _ _ hFr_F
    filter_upwards [htendG.eventually hP, htendG.eventually hF.eventually_analyticAt,
      hG.eventually_analyticAt, hCh_Q₂, hFr, hFG_ev] with y hyP hFy hGy hChy hFry hFGy
    have hyFG : F (G y) = y := hFGy.self_of_nhds
    have hDFG : ∀ v, fderiv ℂ F (G y) (fderiv ℂ G y v) = v := fun v => by
      have hc := ((hFy.differentiableAt.hasFDerivAt.comp y hGy.differentiableAt.hasFDerivAt).fderiv).symm
      have hFGy' : (F ∘ G) =ᶠ[𝓝 y] id := hFGy
      change ((fderiv ℂ F (G y)).comp (fderiv ℂ G y)) v = v
      rw [hc, Filter.EventuallyEq.fderiv_eq hFGy', fderiv_id, ContinuousLinearMap.id_apply]
    intro a b z i hi hV v
    have h1 := hyP a b z i (by rwa [hyFG]) (by rwa [hyFG]) (fderiv ℂ G y v)
    have hθ := (hPbFr F A ξ Hm (G y) hFy (by rw [hyFG]; exact hFry.2.2.1)
      (by rw [hyFG]; exact hFry.2.1)).2.1 (fderiv ℂ G y v)
    have hθ' : rayTheta (rayPullbackConnection F A) (ξ ∘ F) (G y) (fderiv ℂ G y v) =
        rayTheta A ξ y v := by
      rw [hθ, hyFG, hDFG v]
    have hkod : skyKod φ₂ α₂ (fun w => Q₂ (F w)) (G y) (fderiv ℂ G y v) a b z i =
        skyKod φ₂ α₂ Q₂ y v a b z i := by
      rw [ra_pullback_skyKod hFy.differentiableAt (by rw [hyFG]; exact hChy a b z i hi)
        (fderiv ℂ G y v), hyFG, hDFG v]
    simpa only [hyFG, hθ', hkod] using h1

private lemma ra_movingP81_iff_pb (hOsg : T_holo_osgood) (hChart : T_4_3_sky_coord_chart)
    {Λ : ℂ} {ι κ : Type} {S₁ : RayTuple ι} {S₂ : RayTuple κ}
    {V₁ : ι → Set (Fin 5 → ℂ)} {Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {V₂ : κ → Set (Fin 5 → ℂ)} {Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {h : RayHom ι κ} {i : ι} {j : κ} {C : P81SourceComparison}
    (hF : AnalyticAt ℂ h.1 0) (hdet : (jacobian h.1 0).det ≠ 0)
    (hS₂_pb : IsRayObjectT Λ (rayBasePullback h.1 S₂)) :
    IsMovingProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j C ↔
      IsProp81ChartComparison S₁ (rayBasePullback h.1 S₂) V₁ Tcal₁ V₂ Tcal₂
        (id, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2) i j C := by
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  change AnalyticAt ℂ ψ 0 at hF
  change (jacobian ψ 0).det ≠ 0 at hdet
  obtain ⟨G, hG, hGF0, hGF, hFG⟩ := ra_local_inverse_analytic hOsg hF hdet
  have hCh_pb := hChart κ U₂ O₂ φ₂ α₂ c₂ (fun x => Q₂ (ψ x)) hS₂_pb.1.1
  have hFG_ev : ∀ᶠ y in 𝓝 (ψ 0), (fun w => ψ (G w)) =ᶠ[𝓝 y] id :=
    eventually_eventually_nhds.mpr hFG
  have htendG : Tendsto G (𝓝 (ψ 0)) (𝓝 (0 : Point)) := by
    simpa only [hGF0] using hG.continuousAt.tendsto
  have htendF : Tendsto ψ (𝓝 (0 : Point)) (𝓝 (ψ 0)) := hF.continuousAt.tendsto
  have hCh_Q₂ : ∀ᶠ y in 𝓝 (ψ 0), ∀ (a b : Bool) (z : RAAngular) (k : κ),
      AtlasInChart O₂ (Q₂ y a b z) k →
      DifferentiableAt ℂ (fun p : RAIncidence => atlasCoord φ₂ (Q₂ p.1 a b p.2) k) (y, z) := by
    filter_upwards [htendG.eventually hCh_pb, hG.eventually_analyticAt, hFG_ev] with y hyCh hGy hFGy
    intro a b z k hk
    have hy0 : ψ (G y) = y := hFGy.self_of_nhds
    have hpb_d : DifferentiableAt ℂ
        (fun p : RAIncidence => atlasCoord φ₂ (Q₂ (ψ p.1) a b p.2) k) (G y, z) :=
      ((hyCh a b z k (by rwa [hy0])).2.differentiableAt (by decide))
    have hcomp := hpb_d.comp (y, z) (ra_pbInc_deriv hGy.differentiableAt).differentiableAt
    have heq : (fun p : RAIncidence => atlasCoord φ₂ (Q₂ (ψ (G p.1)) a b p.2) k) =ᶠ[𝓝 (y, z)]
        (fun p : RAIncidence => atlasCoord φ₂ (Q₂ p.1 a b p.2) k) := by
      have hp := continuousAt_fst.tendsto.eventually
        (show ∀ᶠ w in 𝓝 ((y, z) : RAIncidence).1, ψ (G w) = w from hFGy)
      filter_upwards [hp] with p hp'; rw [hp']
    exact hcomp.congr_of_eventuallyEq heq.symm
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    intro E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₁ hFr₂
    have hFr₂_G : ∀ᶠ y in 𝓝 (ψ 0),
        IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂
          (fun y => E₂ (G y)) (rayPullbackConnection G A₂) (ιI₂ ∘ G) (ξ₂ ∘ G) (Hm₂ ∘ G) y := by
      refine ra_rayFrameAt_congr_Q (hFG.mono fun y hy => by
        have hy' : ψ (G y) = y := hy
        change Q₂ (ψ (G y)) = Q₂ y
        rw [hy']) ?_
      filter_upwards [htendG.eventually hFr₂, htendG.eventually hCh_pb,
        hG.eventually_analyticAt] with y hyFr hyCh hGy
      exact ra_ray_frame_at_pullback hGy
        (fun a b z k hk => (hyCh a b z k hk).2.differentiableAt (by decide)) hyFr
    have hRes := h4 E₁ A₁ ιI₁ ξ₁ Hm₁ _ _ _ _ _ hFr₁ hFr₂_G
    filter_upwards [hRes, hGF] with x hx hGFx a b z hi hy
    obtain ⟨a', b', z', hs1, hs2, hτ⟩ := hx a b z hi hy
    refine ⟨a', b', z', hs1, hs2, fun τ₁ τ₂ hτ₁ hτ₂ => ?_⟩
    exact hτ τ₁ τ₂ hτ₁ (by simpa only [Function.comp_apply, hGFx] using hτ₂)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    intro E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₁ hFr₂
    have hFr₂_F : ∀ᶠ x in 𝓝 (0 : Point),
        IsRayFrameAt O₂ φ₂ (fun w => Q₂ (ψ w)) G₂ H₂ I₂ Y₂ T₂
          (fun x => E₂ (ψ x)) (rayPullbackConnection ψ A₂) (ιI₂ ∘ ψ) (ξ₂ ∘ ψ) (Hm₂ ∘ ψ) x := by
      filter_upwards [htendF.eventually hFr₂, htendF.eventually hCh_Q₂,
        hF.eventually_analyticAt] with x hxFr hxCh hFx
      exact ra_ray_frame_at_pullback hFx hxCh hxFr
    exact h4 E₁ A₁ ιI₁ ξ₁ Hm₁ _ _ _ _ _ hFr₁ hFr₂_F

private lemma ra_rayComparison_congr_Q₂ {ι κ : Type}
    {U₁ : ι → Set (Fin 5 → ℂ)} {O₁ : ι → ι → Set (Fin 5 → ℂ)}
    {φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α₁ : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c₁ : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q₁ : MPt → Bool → Bool → RAAngular → ι × (Fin 5 → ℂ)}
    {G₁ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H₁ : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I₁ Y₁ T₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {U₂ : κ → Set (Fin 5 → ℂ)} {O₂ : κ → κ → Set (Fin 5 → ℂ)}
    {φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α₂ : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c₂ : κ → κ → (Fin 5 → ℂ) → ℂ}
    {Q₂ Q₂' : MPt → Bool → Bool → RAAngular → κ × (Fin 5 → ℂ)}
    {G₂ : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H₂ : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I₂ Y₂ T₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {h : RayHom ι κ}
    (hQ : Q₂ =ᶠ[𝓝 (0 : MPt)] Q₂')
    (hCmp : IsRayComparisonT (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) h) :
    IsRayComparisonT (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂', G₂, H₂, I₂, Y₂, T₂) h := by
  rcases h with ⟨ψ, V, V', f, f', B⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hCmp
  have hQ0 : Q₂ 0 = Q₂' 0 := hQ.self_of_nhds
  have htend : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [h2] using h1.continuousAt.tendsto
  refine ⟨h1, h2, h3, h4, by rwa [← hQ0], h6, h7, h8, h9, h10, ?_, h12, h13, h14⟩
  filter_upwards [h11, htend.eventually hQ] with x hx hQx
  rcases hx with ⟨r₁, r₂, hr⟩
  refine ⟨r₁, r₂, fun a b z => ?_⟩
  have hqx := hr a b z
  rwa [hQx] at hqx

private lemma ra_contactDual_congr_Q {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q₁ Q₂ : MPt → Bool → Bool → RAAngular → ι × (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {V : ι → Set (Fin 5 → ℂ)} {Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    (hQ : Q₁ =ᶠ[𝓝 (0 : MPt)] Q₂)
    (hC : IsContactDualTranslation (U, O, φ, α, c, Q₁, G, H, I, Y, T) V Tcal) :
    IsContactDualTranslation (U, O, φ, α, c, Q₂, G, H, I, Y, T) V Tcal := by
  obtain ⟨h1, h2, h3⟩ := hC
  have hQ0 : Q₁ 0 = Q₂ 0 := hQ.self_of_nhds
  have hQ_ev : ∀ᶠ x in 𝓝 (0 : MPt), Q₁ =ᶠ[𝓝 x] Q₂ := eventually_eventually_nhds.mpr hQ
  refine ⟨by rwa [← hQ0], h2, ?_⟩
  intro E A ιI ξ Hm hFr
  have hFr1 := ra_rayFrameAt_congr_Q hQ.symm hFr
  filter_upwards [h3 E A ιI ξ Hm hFr1, hQ_ev] with x hx hQx a b z i hi hVi v
  have hx0 : Q₁ x = Q₂ x := hQx.self_of_nhds
  have h1' := hx a b z i (by rwa [hx0]) (by rwa [hx0]) v
  have hkod : skyKod φ α Q₁ x v a b z i = skyKod φ α Q₂ x v a b z i := by
    unfold skyKod
    have hq_ev : (fun x' => atlasCoord φ (Q₁ x' a b z) i) =ᶠ[𝓝 x]
        (fun x' => atlasCoord φ (Q₂ x' a b z) i) :=
      hQx.mono fun y hy => by dsimp only; rw [hy]
    rw [hx0, Filter.EventuallyEq.fderiv_eq hq_ev]
  rw [hx0, hkod] at h1'
  exact h1'

private lemma ra_prop81_congr_Q₂ {ι κ : Type}
    {U₁ : ι → Set (Fin 5 → ℂ)} {O₁ : ι → ι → Set (Fin 5 → ℂ)}
    {φ₁ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α₁ : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c₁ : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q₁ : MPt → Bool → Bool → RAAngular → ι × (Fin 5 → ℂ)}
    {G₁ : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H₁ : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I₁ Y₁ T₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {U₂ : κ → Set (Fin 5 → ℂ)} {O₂ : κ → κ → Set (Fin 5 → ℂ)}
    {φ₂ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α₂ : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c₂ : κ → κ → (Fin 5 → ℂ) → ℂ}
    {Q₂ Q₂' : MPt → Bool → Bool → RAAngular → κ × (Fin 5 → ℂ)}
    {G₂ : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {H₂ : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {I₂ Y₂ T₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {V₁ : ι → Set (Fin 5 → ℂ)} {Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {V₂ : κ → Set (Fin 5 → ℂ)} {Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)}
    {h : RayHom ι κ} {i : ι} {j : κ} {C : P81SourceComparison}
    (hψ : AnalyticAt ℂ h.1 0) (hψ0 : h.1 0 = 0)
    (hQ : Q₂ =ᶠ[𝓝 (0 : MPt)] Q₂')
    (hP : IsProp81ChartComparison (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) V₁ Tcal₁ V₂ Tcal₂ h i j C) :
    IsProp81ChartComparison (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁)
      (U₂, O₂, φ₂, α₂, c₂, Q₂', G₂, H₂, I₂, Y₂, T₂) V₁ Tcal₁ V₂ Tcal₂ h i j C := by
  rcases h with ⟨ψ, V, V', f, f', B⟩
  change AnalyticAt ℂ ψ 0 at hψ
  change ψ 0 = 0 at hψ0
  obtain ⟨h1, h2, h3, h4⟩ := hP
  have htend : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hψ0] using hψ.continuousAt.tendsto
  refine ⟨h1, h2, h3, ?_⟩
  intro E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₁ hFr₂
  have hFr₂' := ra_rayFrameAt_congr_Q hQ.symm hFr₂
  filter_upwards [h4 E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₁ hFr₂', htend.eventually hQ]
    with x hx hQx a b z hi hy
  obtain ⟨a', b', z', hs1, hs2, hτ⟩ := hx a b z hi hy
  exact ⟨a', b', z', by rwa [← hQx], by rwa [← hQx], hτ⟩

private lemma ra_p1_unit_disk (a : Bool) (w : ℂ) :
    ∃ a' w', P1Same a w a' w' ∧ w' ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases hw : ‖w‖ ≤ 1
  · exact ⟨a, w, Or.inl ⟨rfl, rfl⟩, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw⟩
  · have hw : 1 < ‖w‖ := lt_of_not_ge hw
    have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; linarith
    refine ⟨!a, w⁻¹, Or.inr ⟨by cases a <;> decide, hw0, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ hw.le

private lemma ra_atlasNbhd_eventually_sky (hChart : T_4_3_sky_coord_chart)
    {Λ : ℂ} {ι : Type} {S : RayTuple ι} (hS : IsRayObjectT Λ S)
    {V : ι → Set (Fin 5 → ℂ)} :
    match S with
    | (U, O, φ, _, _, Q, _, _, _, _, _) =>
      IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} →
      ∀ᶠ x in 𝓝 (0 : MPt), IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q x a b z} := by
  classical
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  intro hV
  have hAtlas := hS.1.1.1
  have hSky := hS.1.1.2.2.2
  have hCh0 := (hChart ι U O φ α c Q hS.1.1).self_of_nhds
  let K : Set RAAngular := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hPair : ∀ (a b : Bool), ∀ᶠ x in 𝓝 (0 : MPt), ∀ z ∈ K, AtlasIn O φ V (Q x a b z) := by
    intro a b
    have hLoc : ∀ z₀ ∈ K, ∃ (Wx : Set MPt) (Wz : Set RAAngular),
        IsOpen Wx ∧ (0 : MPt) ∈ Wx ∧ IsOpen Wz ∧ z₀ ∈ Wz ∧
        ∀ x ∈ Wx, ∀ z ∈ Wz, AtlasIn O φ V (Q x a b z) := by
      intro z₀ _
      obtain ⟨q, hq_same, hq_V⟩ := hV.2 (Q 0 a b z₀) ⟨a, b, z₀, rfl⟩
      have hi : AtlasInChart O (Q 0 a b z₀) q.1 := hq_same.1
      have hch := hCh0 a b z₀ q.1 hi
      have hcont : ContinuousAt (fun p : RAIncidence => atlasCoord φ (Q p.1 a b p.2) q.1) (0, z₀) :=
        hch.2.continuousAt
      have hmemV : atlasCoord φ (Q 0 a b z₀) q.1 ∈ V q.1 := by
        change φ (Q 0 a b z₀).1 q.1 (Q 0 a b z₀).2 ∈ V q.1
        rw [hq_same.2]; exact hq_V
      have hEv : ∀ᶠ p : RAIncidence in 𝓝 (0, z₀),
          AtlasInChart O (Q p.1 a b p.2) q.1 ∧ atlasCoord φ (Q p.1 a b p.2) q.1 ∈ V q.1 :=
        hch.1.and (hcont.tendsto.eventually ((hV.1 q.1).1.mem_nhds hmemV))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hEv
      obtain ⟨P, hP, R, hR, hPR⟩ := hEv
      obtain ⟨Wx, hWx_sub, hWx_open, h0_Wx⟩ := mem_nhds_iff.mp hP
      obtain ⟨Wz, hWz_sub, hWz_open, hz_Wz⟩ := mem_nhds_iff.mp hR
      refine ⟨Wx, Wz, hWx_open, h0_Wx, hWz_open, hz_Wz, fun x hx z hz => ?_⟩
      have h1 := hPR (hWx_sub hx) (hWz_sub hz)
      exact ⟨(q.1, atlasCoord φ (Q x a b z) q.1), ⟨h1.1, rfl⟩, h1.2⟩
    choose Wx Wz hWx_open h0_Wx hWz_open hz_Wz hCover using hLoc
    let Ufam : RAAngular → Set RAAngular := fun z₀ =>
      if h : z₀ ∈ K then Wz z₀ h else ∅
    have hUopen : ∀ z₀, IsOpen (Ufam z₀) := fun z₀ => by
      by_cases h : z₀ ∈ K
      · simp only [Ufam, h, ↓reduceDIte]; exact hWz_open z₀ h
      · simp only [Ufam, h, ↓reduceDIte]; exact isOpen_empty
    have hUcov : K ⊆ ⋃ z₀, Ufam z₀ := fun z₀ hz₀ =>
      mem_iUnion.mpr ⟨z₀, by simp only [Ufam, hz₀, ↓reduceDIte]; exact hz_Wz z₀ hz₀⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover Ufam hUopen hUcov
    let W_all : Set MPt := ⋂ z₀ ∈ s, if h : z₀ ∈ K then Wx z₀ h else Set.univ
    have hW_mem : W_all ∈ 𝓝 (0 : MPt) := by
      refine Filter.biInter_mem s.finite_toSet |>.mpr fun z₀ _ => ?_
      by_cases h : z₀ ∈ K
      · simp only [h, ↓reduceDIte]; exact (hWx_open z₀ h).mem_nhds (h0_Wx z₀ h)
      · simp only [h, ↓reduceDIte]; exact Filter.univ_mem
    filter_upwards [hW_mem] with x hx z hz
    obtain ⟨z₀, hz₀_s, hz_in⟩ := mem_iUnion₂.mp (hs hz)
    by_cases hK₀ : z₀ ∈ K
    · simp only [Ufam, hK₀, ↓reduceDIte] at hz_in
      have hx_in : x ∈ Wx z₀ hK₀ := by
        have h1 := mem_iInter₂.mp hx z₀ hz₀_s
        simpa only [hK₀, ↓reduceDIte] using h1
      exact hCover z₀ hK₀ x hx_in z hz_in
    · simp only [Ufam, hK₀, ↓reduceDIte] at hz_in
      exact False.elim hz_in
  have hAllPairs : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b, ∀ z ∈ K, AtlasIn O φ V (Q x a b z) :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => hPair a b
  filter_upwards [hSky, hAllPairs] with x hxSky hxK
  refine ⟨hV.1, ?_⟩
  rintro p ⟨a, b, z, rfl⟩
  obtain ⟨a', w₁, h1, hw₁⟩ := ra_p1_unit_disk a z.1
  obtain ⟨b', w₂, h2, hw₂⟩ := ra_p1_unit_disk b z.2
  have hsame : AtlasSame O φ (Q x a b z) (Q x a' b' (w₁, w₂)) :=
    hxSky.1 a b z a' b' (w₁, w₂) ⟨h1, h2⟩
  obtain ⟨q, hq_same, hq_V⟩ := hxK a' b' (w₁, w₂) ⟨hw₁, hw₂⟩
  exact ⟨q, ra_atlasSame_trans hAtlas hsame hq_same, hq_V⟩

private lemma ra_idRayHom_isComparison {Λ : ℂ} {ι : Type} {S : RayTuple ι}
    (hS : IsRayObjectT Λ S) :
    IsRayComparisonT S S (idRayHom S) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  obtain ⟨⟨⟨hAtlas, hCont, ⟨W, hW, hHol⟩, _⟩, hG, hH, hI, hAff, _, _, _, _⟩, _, _, _⟩ := hS
  have hInU : ∀ x ∈ W, ∀ a b z, AtlasIn O φ U (Q x a b z) := by
    intro x hx a b z
    obtain ⟨j, hj, _⟩ := hHol a b (x, z) ⟨hx, mem_univ _⟩
    have hin : AtlasInChart O (Q x a b z) j := hj.self_of_nhds
    refine ⟨(j, atlasCoord φ (Q x a b z) j), ⟨hin, rfl⟩, ?_⟩
    exact (hAtlas.2.1 j (Q x a b z).1).2 (hAtlas.2.2.2.2.1 (Q x a b z).1 j hin)
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0,
    ⟨fun i => ⟨hAtlas.1 i, Subset.rfl⟩, ?_⟩,
    ⟨fun i => ⟨hAtlas.1 i, Subset.rfl⟩, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨a, b, z, rfl⟩; exact hInU 0 (mem_of_mem_nhds hW) a b z
  · rintro p ⟨a, b, z, rfl⟩; exact hInU 0 (mem_of_mem_nhds hW) a b z
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · have hopen : O p.1 p.1 ∈ 𝓝 p.2 := (hAtlas.2.1 p.1 p.1).1.mem_nhds (by rw [(hAtlas.2.2.1 p.1).1]; exact hp)
      exact hopen
    · have heq : (fun y' => atlasCoord φ (p.1, y') p.1) =ᶠ[𝓝 p.2] id := by
        filter_upwards [(hAtlas.1 p.1).mem_nhds hp] with y' hy'
        exact (hAtlas.2.2.1 p.1).2 y' hy'
      exact differentiableAt_id.congr_of_eventuallyEq heq
  · refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · have hopen : O p.1 p.1 ∈ 𝓝 p.2 := (hAtlas.2.1 p.1 p.1).1.mem_nhds (by rw [(hAtlas.2.2.1 p.1).1]; exact hp)
      exact hopen
    · have heq : (fun y' => atlasCoord φ (p.1, y') p.1) =ᶠ[𝓝 p.2] id := by
        filter_upwards [(hAtlas.1 p.1).mem_nhds hp] with y' hy'
        exact (hAtlas.2.2.1 p.1).2 y' hy'
      exact differentiableAt_id.congr_of_eventuallyEq heq
  · intro p q ⟨p₀, hp0, hp0U, hp0q⟩
    exact ⟨p₀, ra_atlasSame_symm hAtlas hp0q, hp0U, ra_atlasSame_symm hAtlas hp0⟩
  · intro p q ⟨p₀, hp0, hp0U, hp0q⟩
    exact ⟨p₀, ra_atlasSame_symm hAtlas hp0q, hp0U, ra_atlasSame_symm hAtlas hp0⟩
  · intro i y j hy hij
    have hc_ne : c i j y ≠ 0 := by
      intro hz
      have hcoc := hCont.1.2.2 i j i y hij (hAtlas.2.2.2.2.1 i j hij)
      rw [hz, mul_zero, hCont.1.2.1 i y hy] at hcoc
      exact zero_ne_one hcoc
    exact ⟨c i j y, hc_ne, fun w => hCont.2.2.2.2 i j y hij w⟩
  · filter_upwards [hW] with x hx
    refine ⟨Prod.mk, Prod.mk, fun a b z => ?_⟩
    obtain ⟨p₀, hp₀, hp₀U⟩ := hInU x hx a b z
    exact ⟨p₀, hp₀, hp₀U, ra_atlasSame_symm hAtlas hp₀⟩
  · intro i j a b
    exact (hG.1 i j a b).mono fun _ hy => hy.2
  · intro i i₂ j j₂ y y₂ _ _ hsame hij hi₂j₂
    have h1 : y₂ = φ i i₂ y := hsame.2.symm
    have h2 : φ i i₂ y ∈ O i₂ j₂ := by rw [← h1]; exact hi₂j₂
    have h3 : φ i j y ∈ O j j₂ := by
      have hji : φ i j y ∈ O j i := hAtlas.2.2.2.2.1 i j hij
      have h1' : y ∈ O i j₂ := (hAtlas.2.2.2.2.2.2.1 i i₂ j₂ y hsame.1 h2).1
      have h2' : φ j i (φ i j y) ∈ O i j₂ := by rw [hAtlas.2.2.2.2.2.1 i j y hij]; exact h1'
      exact (hAtlas.2.2.2.2.2.2.1 j i j₂ (φ i j y) hji h2').1
    rw [h1, hG.2.2 i i₂ j₂ y hsame.1 h2]
    change G i j₂ y = G j j₂ (φ i j y) * G i j y
    exact (hG.2.2 i j j₂ y hij h3).symm
  · intro i j y hy hij
    have hdet : (G i j y).det ≠ 0 := by
      intro hz
      have hcoc := hG.2.2 i j i y hij (hAtlas.2.2.2.2.1 i j hij)
      have hd := congrArg Matrix.det hcoc
      rw [Matrix.det_mul, hz, mul_zero, hG.2.1 i y hy, Matrix.det_one] at hd
      exact zero_ne_one hd
    obtain ⟨a_aff, e_aff, he_ne, hT_eq, hY_eq⟩ := hAff.2.2 i j y hij
    refine ⟨hH.2.2 i j y hij, hdet, ?_, ⟨e_aff, he_ne, hT_eq⟩, ⟨a_aff, hY_eq⟩⟩
    exact (hI.2 i j y hij hy ((hAtlas.2.1 j i).2 (hAtlas.2.2.2.2.1 i j hij))).symm

/-! ### Main Theorem Assembly -/

theorem S_8_3_ray_affine_pullback_v1_v1
    (hCan : T_4_2_ray_canonical)
    (hIncCore : T_4_2_sky_incidence_core)
    (hTBCore : T_4_2_tractor_bundle_core)
    (hNormCore : T_4_2_tractor_normal_core)
    (hFrCore : T_4_2_ray_frame_core)
    (hTwCore : T_4_2_ray_twist_section)
    (hRuCore : T_4_2_ray_rulings)
    (hSkyKod : T_4_2_sky_kodaira)
    (hRec : T_4_3_ray_recognition)
    (hPbObj : T_4_3_ray_object_pullback)
    (hPbFr : T_4_3_ray_frame_pullback)
    (hChart : T_4_3_sky_coord_chart)
    (hCmpFr : T_8_1_comparison_frame_pullback_v1)
    (hGen : T_8_3_general_germ_physical_hom_v1)
    (hOsg : T_holo_osgood) :
    T_8_3_ray_affine_pullback_v1 := by
  refine ⟨fun Λ κ hκ S₂ hS₂ g₂ hg₂ hN₂ ρ₀ E₂ φ₂ ψ₂ hNC =>
      ra_shrink_admissible_normal_chart hCan hIncCore hTBCore hNormCore hFrCore hTwCore
        hRuCore hSkyKod hRec hPbObj hPbFr hChart hCmpFr hGen hκ hS₂ hg₂ hNC,
    fun ι κ S₁ S₂ ρ' E₂ φ₂ ψ₂ h A => ra_physComp_iff_pb S₁ S₂ ρ' E₂ φ₂ ψ₂ h A,
    ⟨fun Λ κ S₂ F V₂ Tcal₂ hF hdet hPb =>
        ra_contactDualAt_iff_pb hOsg hPbFr hChart hF hdet hPb,
      fun Λ ι κ S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j C hF hdet hPb =>
        ra_movingP81_iff_pb hOsg hChart hF hdet hPb⟩,
    ⟨fun Λ ι S hS V => ra_atlasNbhd_eventually_sky hChart hS,
      fun Λ ι S hS => ra_idRayHom_isComparison hS,
      fun φ ψ a hφ hψ hleft => ra_right_inv_of_left_inv hφ hψ hleft,
      fun Λ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hNC F A hball hDF => ra_det_of_physBase hNC hball hDF,
      fun ι κ U₁ O₁ φ₁ α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁ U₂ O₂ φ₂ α₂ c₂ Q₂ Q₂' G₂ H₂ I₂ Y₂ T₂ h hQ hCmp =>
        ra_rayComparison_congr_Q₂ hQ hCmp,
      fun ι U O φ α c Q₁ Q₂ G H I Y T V Tcal hQ hC => ra_contactDual_congr_Q hQ hC,
      fun ι κ U₁ O₁ φ₁ α₁ c₁ Q₁ G₁ H₁ I₁ Y₁ T₁ U₂ O₂ φ₂ α₂ c₂ Q₂ Q₂' G₂ H₂ I₂ Y₂ T₂
          V₁ Tcal₁ V₂ Tcal₂ h i j C hψ hψ0 hQ hP =>
        ra_prop81_congr_Q₂ hψ hψ0 hQ hP⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
