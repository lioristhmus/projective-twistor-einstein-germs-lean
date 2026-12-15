module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_flagged_bundle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_raywise_local_twistor_descent_and_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_point_pencil_and_affine_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_hit_atlas_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_connection_analytic_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_ode_data_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_flag_transport_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem j6_hit_geo {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    IsGeodesicFlowOn g R K T γ := h.2.2.2.2.2.2.1

private theorem j6_hit_kbound {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (h : IsHitFlowData g F γ ρ₀ R K T) :
    ∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
      ‖(F y).mulVec (nullDir d z)‖ < K := h.2.2.2.2.2.2.2.1

private theorem j6_frame_det_ne_zero {M F : Matrix Index Index ℂ}
    (hGram : Fᵀ * M * F = FixedTangent.metric) : F.det ≠ 0 := by
  have hmet : FixedTangent.metric.det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  intro h0
  have hd := congrArg Matrix.det hGram
  rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hd
  exact hmet hd.symm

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

private theorem j6_lt_of_lt_div_five {a r : ℝ} (hr : 0 < r) (h : a < r / 5) : a < r := by
  linarith only [hr, h]

theorem S_j_2_regular_flagged_bundle_v6_v1
    (hj2 : T_j_2_raywise_local_twistor_descent_and_naturality_v1)
    (hj4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (h42hit : T_j_2_regular_hit_atlas_v6)
    (hspeed : T_4_2_hit_speed)
    (hLT : T_j_2_regular_connection_analytic_v6)
    (hode : T_j_2_regular_ode_data_v6)
    (hflag : T_j_2_regular_flag_transport_v6) : T_j_2_regular_flagged_bundle_v6 := by
  intro gE hg0 d hd
  have hp1_ne : ∀ (i : Bool) (u : ℂ), p1Spinor i u ≠ 0 := by
    intro i u h0
    have h := congrFun h0 (p1Hat i)
    simp only [p1Spinor, ↓reduceIte, Pi.zero_apply, one_ne_zero] at h
  rcases h42hit gE hg0 with ⟨F, γ, ρ₀, R, K, T, h42⟩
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
  have hr₁ : 0 < d / 4 := by positivity
  have ht₁ : 0 < d / (4 * (K+1)) := by positivity
  rcases hode hg0 hRpos h3RT hRρ hKpos hr₁ ht₁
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
  have hγ_stay : ∀ (x k : Point) (t : ℂ), ‖x‖ < r_loc → ‖k‖ < K → ‖t‖ < T_loc → ‖γ x k t‖ < d := by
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
        hbound (Metric.mem_ball_self hTpos)
        (by simpa only [Metric.mem_ball, dist_zero_right] using ht.trans_le hTloc_le_T)
    have hγ0 : γ x k 0 = x := ((j6_hit_geo hHitData).2 x k (hx.trans_le hrloc_le_R) hk).1
    rw [hγ0, sub_zero] at hmv
    have hTbd : (K + 1) * ‖t‖ < d / 4 := by
      have h1 : T_loc ≤ d / (4 * (K + 1)) := hTloc_le_cap.trans (min_le_right _ _)
      have hK1 : (0 : ℝ) < K + 1 := by linarith only [hKpos]
      have h2 : (K + 1) * T_loc ≤ d / 4 := by
        rw [le_div_iff₀ (show (0 : ℝ) < 4 * (K + 1) by linarith only [hK1])] at h1
        linarith only [h1]
      exact (mul_lt_mul_of_pos_left ht hK1).trans_le h2
    have hxbd : ‖x‖ < d / 4 :=
      hx.trans_le (hrloc_le_cap.trans (min_le_right _ _))
    calc ‖γ x k t‖ = ‖(γ x k t - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖γ x k t - x‖ + ‖x‖ := norm_add_le _ _
      _ < d / 4 + d / 4 := by linarith only [hmv, hTbd, hxbd]
      _ < d := by linarith only [hd]
  clear h42hit hode hg0 h3RT hRρ hgReg hFam hγAn hFClose hγVel hHitData hRpos hKpos hTpos
  have hA_prop : ∀ y : Point, ‖y‖ < R → ∀ v : Point,
      (j2RegularLTConnV6 gE F y v).trace = 0 ∧
      ∀ a : ℂ, j2RegularLTConnV6 gE F y (a • v) = a • j2RegularLTConnV6 gE F y v :=
    fun y hy v =>
      ⟨(hLT.2.1 hy hgRegR hRadR v).2.2.2.2,
       fun a => hLT.1 gE F y v a⟩
  let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
  let φ := hitTransition F γ T_loc r_loc e
  have hTransLoc : IsHitTransition F γ T_loc r_loc e φ :=
    (hTrans r_loc T_loc hrloc_pos hrloc_le_R h3rloc hTloc_le_T (Bool × Bool) e).1
  have hJ2Desc := hj2.1.2.2.2.2 gE F γ R r_loc K T_loc r_loc T_loc (Bool × Bool) e φ
    (j2RegularLTConnV6 gE F) P_LT (fun _ => 1)
    hHitLoc hrloc_pos le_rfl h3rloc le_rfl hTransLoc hA_prop hP_diff
    hP_ode
    (fun _ _ => differentiableOn_const _)
    (fun _ _ => Matrix.det_one)
  have h1inv : (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ = 1 := by
    apply Matrix.inv_eq_right_inv; simp only [Matrix.mul_one]
  have hhol := (hTrans r_loc T_loc hrloc_pos hrloc_le_R h3rloc hTloc_le_T (Bool × Bool) e).2 φ hTransLoc
  have hnzs := (hspeed gE F γ R r_loc K T_loc r_loc T_loc (Bool × Bool) e φ
    hHitLoc hrloc_pos le_rfl h3rloc le_rfl hTransLoc).1
  refine ⟨F, γ, R, r_loc, K, T_loc, P_LT, hHitLoc, hRadR, hTransLoc, hhol,
    hrloc_le_cap.trans (min_le_right _ _), hγ_stay, hP_diff,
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
        (fun t => j1FullSpinConn
          (SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ (hitBase i w) (canonDir F i w) t) (deriv (γ (hitBase i w) (canonDir F i w)) t)))
          (SpinConnectionAlgebra.beta (j6FrameConn gE F (γ (hitBase i w) (canonDir F i w) t) (deriv (γ (hitBase i w) (canonDir F i w)) t)))
          (i3SolderMat ((F (γ (hitBase i w) (canonDir F i w) t))⁻¹.mulVec ((normalSchoutenSharp gE (γ (hitBase i w) (canonDir F i w) t)).mulVec (deriv (γ (hitBase i w) (canonDir F i w)) t))))
          (j2NullSolder (κ t) (π t)))
        (fun t => (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ * P_LT (hitBase i w) (canonDir F i w) t * 1) := by
      have hO := (hP_ode (hitBase i w) (canonDir F i w) hyi hki)
      refine ⟨hO.1, by simp only [hO.2.1, h1inv, Matrix.mul_one], fun t ht a b => ?_⟩
      have hv := hvF_eq t ht
      have hsol : i3SolderMat ((F (γ (hitBase i w) (canonDir F i w) t))⁻¹.mulVec
          (deriv (γ (hitBase i w) (canonDir F i w)) t)) = j2NullSolder (κ t) (π t) := by
        rw [hv]; rfl
      simpa only [j2RegularLTConnV6, hsol, h1inv, Matrix.one_mul, Matrix.mul_one] using hO.2.2 t ht a b
    have hres := hflag.2 Metric.isOpen_ball (convex_ball 0 T_loc) hτ_ball hPar hκ0 hπ0
      (hnzs i j w hw).1 (hp1_ne j.1 ((φ i j w) 3)) (hp1_ne j.2 ((φ i j w) 4)) hNullTau hODE_match
    simpa only [hitContactScale, inv_inv, j2RayLTTransition, e, Equiv.refl_apply] using hres
  · intro x hx
    have hSkyX := hJ2Desc.2.2.1 x hx
    have hEx_simp : ∀ (a b : Bool) (z : ℂ × ℂ),
        ((1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ *
          P_LT x ((F x).mulVec (nullDir (a, b) z)) (skyBranch F γ T_loc r_loc x (a, b) z).2.2 * 1) =
        P_LT x ((F x).mulVec (nullDir (a, b) z)) (skyBranch F γ T_loc r_loc x (a, b) z).2.2 := by
      intro a b z; simp only [h1inv, Matrix.one_mul, Matrix.mul_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      simpa only [hEx_simp] using (hSkyX.1 a b).1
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
          (fun t => j1FullSpinConn
            (SpinConnectionAlgebra.alpha (j6FrameConn gE F (γ x ((F x).mulVec (nullDir (a, b) z)) t)
              (deriv (γ x ((F x).mulVec (nullDir (a, b) z))) t)))
            (SpinConnectionAlgebra.beta (j6FrameConn gE F (γ x ((F x).mulVec (nullDir (a, b) z)) t)
              (deriv (γ x ((F x).mulVec (nullDir (a, b) z))) t)))
            (i3SolderMat ((F (γ x ((F x).mulVec (nullDir (a, b) z)) t))⁻¹.mulVec ((normalSchoutenSharp gE (γ x ((F x).mulVec (nullDir (a, b) z)) t)).mulVec (deriv (γ x ((F x).mulVec (nullDir (a, b) z))) t))))
            (j2NullSolder (κ t) (π t)))
          (fun t => (1 : Matrix (Fin 4) (Fin 4) ℂ)⁻¹ * P_LT x ((F x).mulVec (nullDir (a, b) z)) t * 1) := by
        have hO := (hP_ode x ((F x).mulVec (nullDir (a, b) z)) hx_r hk_x)
        refine ⟨hO.1, by simp only [hO.2.1, h1inv, Matrix.mul_one], fun t ht p q => ?_⟩
        have hv := hvF_eq t ht
        have hsol : i3SolderMat ((F (γ x ((F x).mulVec (nullDir (a, b) z)) t))⁻¹.mulVec
            (deriv (γ x ((F x).mulVec (nullDir (a, b) z))) t)) = j2NullSolder (κ t) (π t) := by
          rw [hv]; rfl
        simpa only [j2RegularLTConnV6, hsol, h1inv, Matrix.one_mul, Matrix.mul_one] using hO.2.2 t ht p q
      have hres := hflag.2 Metric.isOpen_ball (convex_ball 0 T_loc) hτx_ball hPar hκ0 hπ0 hbr_spec.2.1
        (hp1_ne a ((skyBranch F γ T_loc r_loc x (a, b) z).1 3))
        (hp1_ne b ((skyBranch F γ T_loc r_loc x (a, b) z).1 4)) hNullTau hODE_match
      simp only [hEx_simp] at hres
      obtain ⟨⟨α, β, _, _, _, hMvec, hMcov⟩, hLimg, hHimg, hAimg, hPair⟩ := hres
      have hπ_ne := hp1_ne b z.2
      refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
        hLimg, hHimg, hAimg, ?_, ?_, hPair, fun c₁ c₂ hc => ?_⟩
      · dsimp only [j2SkyFlagLineSec]
        rw [hMvec]
        exact Submodule.smul_mem _ β (Submodule.subset_span (Set.mem_singleton _))
      · dsimp only [j2SkyFlagAnnSec]
        rw [hMcov]
        exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _))
      have hPb := j6_part2_pencil_basic hj4 _ (nullDir (a, b) z) c₁ c₂ h1.1 hnd.1 hnd.2 hc
      have hSand := j6_pencil_flag_sandwich (p1Spinor a z.1) (p1Spinor b z.2) hπ_ne c₁ c₂ hc
      have hSolEq : i3SolderMat (nullDir (a, b) z) = j2NullSolder (p1Spinor a z.1) (p1Spinor b z.2) := rfl
      refine ⟨hPb.1, hPb.2.1, ?_, ?_⟩
      · intro v hv
        have hv' : v ∈ (Matrix.toLin' (P_LT x ((F x).mulVec (nullDir (a, b) z))
            (skyBranch F γ T_loc r_loc x (a, b) z).2.2) '' (j2FlagLine (p1Spinor b z.2) : Set (Fin 4 → ℂ))) := by
          rw [hLimg]; exact hv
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
        rw [hHimg] at hmem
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

end ProjectiveTwistorEinsteinGerms.Cards

end
