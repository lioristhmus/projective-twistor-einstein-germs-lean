module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_exponential_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_record_reality_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_complexify_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_analytic_cone_flat_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.Linarith

/-!
# Solution Card for S3 Helper S3.1a (`S_h_4c2d_lorentz_family_normal_metric_v1_projective_v1_v1`)

Proves `T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1`:
1. Real-slice → paired-complex automatic Identity-Theorem upgrade (`s31a_part1`).
2. Whole-parameter normalized cone flat `f₁`, relative sky parent `P_open`, decoded holomorphic
   Einstein metric `G`, symmetric normal Einstein family `gN`, and globally glued mutual-inverse
   geodesic exponential diffeomorphisms `(φ_exp, ψ_exp)` (`s31a_part2`).
3. Universal calibrated-affine comparison germ uniqueness for all complex `Λ : ℂ` (`s31a_part3`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Schwarz Reflection and Ricci Analyticity Primitives -/

private lemma s31a_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p := by
  ext i
  · exact star_star (p.1 i)
  · exact star_star p.2

private lemma s31a_h4ConjParam_zero {k : ℕ} :
    h4ConjParamV1 (0 : H1PassiveParameterV1 k) = 0 := by
  ext i <;> simp [h4ConjParamV1, conjVec]

private lemma s31a_h4ConjParam_dist {k : ℕ} (p q : H1PassiveParameterV1 k) :
    dist (h4ConjParamV1 p) (h4ConjParamV1 q) = dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq]
  congr 1
  · simp only [dist_eq_norm, Pi.norm_def]
    congr 1
    refine Finset.sup_congr rfl fun i _ => ?_
    change ‖star (p.1 i) - star (q.1 i)‖₊ = ‖p.1 i - q.1 i‖₊
    rw [← star_sub, nnnorm_star]
  · simp only [dist_eq_norm, h4ConjParamV1]
    rw [← star_sub, norm_star]

private lemma s31a_h4ConjParam_continuous {k : ℕ} :
    Continuous (h4ConjParamV1 (k := k)) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_star.comp continuous_snd)

private lemma s31a_h4ConjParam_ofReal {k : ℕ} (s : (Fin k → ℝ) × ℝ) :
    h4ConjParamV1 (h4OfRealParamV1 s) = h4OfRealParamV1 s := by
  ext i
  · simp [h4ConjParamV1, h4OfRealParamV1, conjVec, ofRealVec]
  · simp [h4ConjParamV1, h4OfRealParamV1]

private lemma s31a_hasDerivAt_pi {ι : Type*} [Fintype ι] {f : ℂ → ι → ℂ} {v : ι → ℂ} {t : ℂ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (v i) t) : HasDerivAt f v t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi := hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  convert hpi using 1
  ext i; simp

private lemma s31a_schwarz_analyticOnNhd
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hOsg : T_holo_osgood)
    (c : E → E) (hc_add : ∀ x y, c (x + y) = c x + c y)
    (hc_smul : ∀ (a : ℂ) (x : E), c (a • x) = star a • c x)
    (hc_norm : ∀ x, ‖c x‖ = ‖x‖)
    {U : Set E} (hU : IsOpen U) {f : E → ℂ} (hf : AnalyticOnNhd ℂ f (c '' U)) :
    AnalyticOnNhd ℂ (fun x => star (f (c x))) U := by
  have hc_sub : ∀ x y, c (x - y) = c x - c y := fun x y => by
    have h := hc_add (x - y) y
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have hc_cont : Continuous c :=
    continuous_iff_continuousAt.mpr fun x =>
      Metric.continuousAt_iff.mpr fun ε hε =>
        ⟨ε, hε, fun y hy => by simpa only [dist_eq_norm, ← hc_sub, hc_norm] using hy⟩
  refine hOsg E U (fun x => star (f (c x))) hU fun x hx => ?_
  have hfx : DifferentiableAt ℂ f (c x) := (hf (c x) ⟨x, hx, rfl⟩).differentiableAt
  let L : E →L[ℂ] ℂ := fderiv ℂ f (c x)
  let Lbar : E →L[ℂ] ℂ :=
    { toFun := fun v => star (L (c v))
      map_add' := fun u v => by simp [hc_add, map_add]
      map_smul' := fun a v => by simp [hc_smul, map_smul]
      cont := continuous_star.comp (L.continuous.comp hc_cont) }
  have hDiff : HasFDerivAt (fun y => star (f (c y))) Lbar x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hL := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfx.hasFDerivAt)
    have hc0 : c 0 = 0 := by simpa using hc_smul 0 0
    have hTend : Tendsto c (𝓝 (0 : E)) (𝓝 (0 : E)) := by
      simpa only [hc0] using hc_cont.continuousAt (x := (0 : E)).tendsto
    have hComp := hL.comp_tendsto hTend
    refine (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
    filter_upwards [Asymptotics.isLittleO_iff.mp hComp hε] with h hh
    have hnormL : ‖star (f (c (x + h))) - star (f (c x)) - Lbar h‖ =
        ‖f (c x + c h) - f (c x) - L (c h)‖ := by
      change ‖star (f (c (x + h))) - star (f (c x)) - star (L (c h))‖ = _
      rw [hc_add, ← star_sub, ← star_sub, norm_star]
    rw [hnormL, ← hc_norm h]
    exact hh
  exact hDiff.differentiableAt.differentiableWithinAt

private lemma s31a_analyticAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) :
    AnalyticAt ℂ (fun z => (M z).det) x := by
  have hEq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) * ∏ i : n, M z (σ i) i := by
    funext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hAn (σ i) i)

private lemma s31a_analyticAt_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ} {x : E}
    (hAn : ∀ i j : n, AnalyticAt ℂ (fun z => M z i j) x) (hDet : (M x).det ≠ 0) :
    ∀ i j : n, AnalyticAt ℂ (fun z => (M z)⁻¹ i j) x := by
  intro i j
  have hAdjAn : AnalyticAt ℂ (fun z => (M z).adjugate i j) x := by
    have hEq : (fun z => (M z).adjugate i j) =
        fun z => (Matrix.updateRow (M z) j (Pi.single i 1)).det := by
      funext z; rw [Matrix.adjugate_apply]
    rw [hEq]
    refine s31a_analyticAt_det fun r c => ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne hr]; exact hAn r c
  have hInvEq : (fun z => (M z)⁻¹ i j) = fun z => ((M z).det)⁻¹ * (M z).adjugate i j := by
    funext z; simp [Matrix.inv_def, smul_eq_mul]
  rw [hInvEq]
  exact ((s31a_analyticAt_det hAn).inv hDet).fun_mul hAdjAn

private lemma s31a_analyticAt_coordPartial {f : Point → ℂ} {x : Point} (hf : AnalyticAt ℂ f x)
    (i : Index) : AnalyticAt ℂ (coordPartial i f) x := by
  have heq : coordPartial i f =ᶠ[𝓝 x] fun y => fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    have hsh : HasDerivAt (shift y i) (Pi.single i (1 : ℂ)) (0 : ℂ) := by
      refine s31a_hasDerivAt_pi fun j => ?_
      by_cases hj : j = i
      · subst hj; simpa [shift] using (hasDerivAt_const (0 : ℂ) (y j)).fun_add (hasDerivAt_id (0 : ℂ))
      · simpa [shift, hj] using hasDerivAt_const (0 : ℂ) (y j)
    have hfy : HasFDerivAt f (fderiv ℂ f y) (shift y i (0 : ℂ)) := by
      rw [CoordinateFields.shift_zero]; exact hy.differentiableAt.hasFDerivAt
    exact (hfy.comp_hasDerivAt (0 : ℂ) hsh).deriv
  exact ((((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : Point)).analyticAt
    (fderiv ℂ f x)).comp hf.fderiv) :
      AnalyticAt ℂ (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x).congr heq.symm

private lemma s31a_analyticAt_ricci {g : MetricField} {x : Point}
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c) x := by
  have hConn : ∀ a b m : Index, AnalyticAt ℂ (fun y =>
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) x :=
    fun a b m => ActualMetricCovariantSlotCommutator.analyticAt_connection g x hg hdet a b m
  have hCurv : ∀ a b c d : Index, AnalyticAt ℂ (fun y =>
      curvature g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b c d) x := by
    intro a b c d
    unfold curvature raisedCurvature
    refine Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg d m).fun_mul ?_
    refine ((s31a_analyticAt_coordPartial (hConn b c m) a).fun_sub
      (s31a_analyticAt_coordPartial (hConn a c m) b)).fun_add ?_
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      ((hConn a n m).fun_mul (hConn b c n)).fun_sub ((hConn b n m).fun_mul (hConn a c n))
  unfold WaveMetricGeometry.ricci
  refine Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun d _ => ?_
  have hInv : AnalyticAt ℂ (fun y =>
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g y a d) x := by
    simpa only [ActualMetricCovariantSlotCommutator.ordinaryMetricInverse] using
      s31a_analyticAt_inv hg hdet a d
  exact hInv.fun_mul (hCurv a b c d)

private lemma s31a_calibratedPt_mem_slit :
    f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) := by
  refine ⟨?_, ?_⟩
  · simp [f1SkyConeSet, f1CalibratedConePt]
  · simp [f1SkyConeSlot, f1SlitPlane, f1CalibratedConePt]

/-! ### Section 2: Part 1 — Real-Slice → Paired-Complex Automatic Upgrade (Identity Theorem) -/

private lemma s31a_part1
    (hBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (h84r : T_8_4_record_reality_equiv)
    (h84b : T_8_4_real_complexify_basic)
    (h84c : T_8_4_conj_holomorphic)
    (hOsg : T_holo_osgood) :
    ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (realBase realRetained : Set (Fin k → ℝ)),
      IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
      let K_R : Set (H1PassiveParameterV1 k) :=
        h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
      ∃ Ω₀ : Set (H1PassiveParameterV1 k),
        IsPairedLorentzCompatibleOpFamilyV1Projective F K_R Ω₀ := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F realBase realRetained hReal
  obtain ⟨hRB_open, hRR_comp, hRR_ne, hRR_sub, _, hRR_ret, _, hRealSlice⟩ := hReal
  let K_R : Set (H1PassiveParameterV1 k) :=
    h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
  obtain ⟨_, _, _, _, _, Ω, _, G, _, _, hΩ_open, hKΩ, _, _, _, _, _, hΛ_an, hRecFull,
      _, _, _, hCompAn, _, _⟩ := hBridge a Tin Rrad D L O sites F
  have hOfReal_cont : Continuous (h4OfRealParamV1 (k := k)) :=
    (continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (Complex.continuous_ofReal.comp continuous_snd)
  have hKR_comp : IsCompact K_R :=
    (hRR_comp.prod (isCompact_closedBall (0 : ℝ) Rrad)).image hOfReal_cont
  have hKR_ne : K_R.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hRR_ne
    have hR0 : (0 : ℝ) ≤ Rrad := by linarith [F.base.amplitude_lower]
    exact ⟨h4OfRealParamV1 (s₀, 0), (s₀, 0), ⟨hs₀, Metric.mem_closedBall_self hR0⟩, rfl⟩
  have hKR_sub_ret : K_R ⊆ a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    refine ⟨hRR_ret ⟨s, hs, rfl⟩, ?_⟩
    simpa [h4OfRealParamV1, Metric.mem_closedBall, dist_zero_right, Complex.norm_real] using ht
  have hKR_sym : ∀ p ∈ K_R, h4ConjParamV1 p ∈ K_R := by
    rintro _ ⟨st, hst, rfl⟩
    rw [s31a_h4ConjParam_ofReal]; exact ⟨st, hst, rfl⟩
  let eL : (Fin (k + 1) → ℂ) ≃ₗ[ℂ] H1PassiveParameterV1 k :=
    { toFun := fun v => (fun i : Fin k => v i.castSucc, v (Fin.last k))
      invFun := fun p => Fin.snoc p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
      right_inv := fun p => by
        ext i <;> simp [Fin.snoc] }
  let e : (Fin (k + 1) → ℂ) ≃L[ℂ] H1PassiveParameterV1 k := eL.toContinuousLinearEquiv
  have he_real : ∀ (s₀ : Fin k → ℝ) (t₀ : ℝ) (u : Fin (k + 1) → ℝ),
      h4OfRealParamV1 (s₀, t₀) + e (ofRealVec u) =
        h4OfRealParamV1 (s₀ + fun i => u i.castSucc, t₀ + u (Fin.last k)) := fun s₀ t₀ u => by
    ext i
    · change (s₀ i : ℂ) + (u i.castSucc : ℂ) = ((s₀ i + u i.castSucc : ℝ) : ℂ); push_cast; rfl
    · change (t₀ : ℂ) + (u (Fin.last k) : ℂ) = ((t₀ + u (Fin.last k) : ℝ) : ℂ); push_cast; rfl
  have hBall_ex : ∀ p₀ ∈ K_R, ∃ δ : ℝ, 0 < δ ∧
      Metric.ball p₀ δ ⊆ Ω ∩ F.param ∧
      (∀ p ∈ Metric.ball p₀ δ, h4ConjParamV1 p ∈ Metric.ball p₀ δ) ∧
      (∀ p ∈ Metric.ball p₀ δ,
        let pbar := h4ConjParamV1 p
        L pbar.1 pbar.2 = star (L p.1 p.2) ∧
        ∀ r : ℕ,
          germPlusRecord (L pbar.1 pbar.2) (fun x => G (pbar, x)) r =
            recordConjPlus r (germMinusRecord (L p.1 p.2) (fun x => G (p, x)) r) ∧
          germMinusRecord (L pbar.1 pbar.2) (fun x => G (pbar, x)) r =
            recordConjMinus r (germPlusRecord (L p.1 p.2) (fun x => G (p, x)) r)) := by
    intro p₀ hp₀
    rcases hp₀ with ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, rfl⟩
    have hp₀_mem : h4OfRealParamV1 (s₀, t₀) ∈ Ω ∩ F.param :=
      ⟨hKΩ (hKR_sub_ret ⟨(s₀, t₀), ⟨hs₀, ht₀⟩, rfl⟩),
       F.param_retained (hKR_sub_ret ⟨(s₀, t₀), ⟨hs₀, ht₀⟩, rfl⟩)⟩
    have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) Tin := by
      have htR : ‖t₀‖ ≤ Rrad := by simpa [Metric.mem_closedBall, dist_zero_right] using ht₀
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt htR F.base.amplitude_upper
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp (hΩ_open.inter F.param_open) _ hp₀_mem
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hRB_open s₀ (hRR_sub hs₀)
    obtain ⟨δ₃, hδ₃, hB₃⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball t₀ ht₀_ball
    let δ : ℝ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    let B : Set (H1PassiveParameterV1 k) := Metric.ball (h4OfRealParamV1 (s₀, t₀)) δ
    have hB_sub : B ⊆ Ω ∩ F.param := (Metric.ball_subset_ball (min_le_left _ _)).trans hB₁
    have hB_sym : ∀ p ∈ B, h4ConjParamV1 p ∈ B := fun p hp => by
      change dist (h4ConjParamV1 p) (h4OfRealParamV1 (s₀, t₀)) < δ
      rw [← s31a_h4ConjParam_ofReal (s₀, t₀), s31a_h4ConjParam_dist]
      exact hp
    have hB_im : h4ConjParamV1 '' B = B := by
      ext p; constructor
      · rintro ⟨q, hq, rfl⟩; exact hB_sym q hq
      · intro hp; exact ⟨h4ConjParamV1 p, hB_sym p hp, s31a_h4ConjParam_invol p⟩
    have hIdBall : ∀ f g : H1PassiveParameterV1 k → ℂ,
        AnalyticOnNhd ℂ f B → AnalyticOnNhd ℂ g B →
        (∀ s ∈ Metric.ball s₀ δ, ∀ t ∈ Metric.ball t₀ δ,
          f (h4OfRealParamV1 (s, t)) = g (h4OfRealParamV1 (s, t))) →
        ∀ p ∈ B, f p = g p := by
      intro f g hf hg hreal
      let Ff : (Fin (k + 1) → ℂ) → ℂ := fun v => f (h4OfRealParamV1 (s₀, t₀) + e v)
      let Gg : (Fin (k + 1) → ℂ) → ℂ := fun v => g (h4OfRealParamV1 (s₀, t₀) + e v)
      have h0B : h4OfRealParamV1 (s₀, t₀) ∈ B := Metric.mem_ball_self hδ
      have hAnT : AnalyticAt ℂ (fun v : Fin (k + 1) → ℂ => h4OfRealParamV1 (s₀, t₀) + e v) 0 :=
        analyticAt_const.add (e.toContinuousLinearMap.analyticAt 0)
      have hFf : AnalyticAt ℂ Ff 0 := (hf _ h0B).comp_of_eq hAnT (by simp)
      have hGg : AnalyticAt ℂ Gg 0 := (hg _ h0B).comp_of_eq hAnT (by simp)
      have hEqReal : ∀ᶠ u in 𝓝 (0 : Fin (k + 1) → ℝ), Ff (ofRealVec u) = Gg (ofRealVec u) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Fin (k + 1) → ℝ) hδ] with u hu
        have hu' : ‖u‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hu
        have hs_mem : s₀ + (fun i : Fin k => u i.castSucc) ∈ Metric.ball s₀ δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          refine lt_of_le_of_lt ?_ hu'
          exact pi_norm_le_iff_of_nonneg (norm_nonneg u) |>.mpr fun i => norm_le_pi_norm u i.castSucc
        have ht_mem : t₀ + u (Fin.last k) ∈ Metric.ball t₀ δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact lt_of_le_of_lt (norm_le_pi_norm u (Fin.last k)) hu'
        simpa only [Ff, Gg, he_real] using hreal _ hs_mem _ ht_mem
      have hEq0 : Ff =ᶠ[𝓝 (0 : Fin (k + 1) → ℂ)] Gg :=
        h84b.2.2.2.2.2.1 (k + 1) Ff Gg hFf hGg hEqReal
      have hEqp₀ : f =ᶠ[𝓝 (h4OfRealParamV1 (s₀, t₀))] g := by
        have hTend : Tendsto (fun p : H1PassiveParameterV1 k => e.symm (p - h4OfRealParamV1 (s₀, t₀)))
            (𝓝 (h4OfRealParamV1 (s₀, t₀))) (𝓝 0) := by
          have h0 : e.symm (h4OfRealParamV1 (s₀, t₀) - h4OfRealParamV1 (s₀, t₀)) = 0 := by simp
          rw [← h0]
          exact ((e.symm.continuous.comp (continuous_id.sub continuous_const)).continuousAt
            (x := h4OfRealParamV1 (s₀, t₀))).tendsto
        filter_upwards [hEq0.comp_tendsto hTend] with p hp
        simpa only [Ff, Gg, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel] using hp
      exact fun p hp => hf.eqOn_of_preconnected_of_eventuallyEq hg
        (convex_ball _ δ).isPreconnected h0B hEqp₀ hp
    have hSchwarzB : ∀ f : H1PassiveParameterV1 k → ℂ, AnalyticOnNhd ℂ f B →
        AnalyticOnNhd ℂ (fun p => star (f (h4ConjParamV1 p))) B := fun f hf =>
      s31a_schwarz_analyticOnNhd hOsg h4ConjParamV1
        (fun x y => by ext i <;> simp [h4ConjParamV1, conjVec])
        (fun c x => by ext i <;> simp [h4ConjParamV1, conjVec])
        (fun x => by rw [← dist_zero_right, ← s31a_h4ConjParam_zero, s31a_h4ConjParam_dist, dist_zero_right])
        Metric.isOpen_ball (by rw [hB_im]; exact hf)
    have hRealPt : ∀ s ∈ Metric.ball s₀ δ, ∀ t ∈ Metric.ball t₀ δ,
        let p := h4OfRealParamV1 (s, t)
        IsLorentzRealRecordPair (L p.1 p.2)
          (germPlusRecord (L p.1 p.2) (fun x => G (p, x)))
          (germMinusRecord (L p.1 p.2) (fun x => G (p, x))) := by
      intro s hs t ht
      have hsB : s ∈ realBase := hB₂ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hs)
      have htB : t ∈ Metric.ball (0 : ℝ) Tin :=
        hB₃ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht)
      have hpB : h4OfRealParamV1 (s, t) ∈ B := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · have hs' : dist s s₀ < δ := Metric.mem_ball.mp hs
          rw [dist_eq_norm, Pi.norm_def] at hs' ⊢
          refine lt_of_eq_of_lt ?_ hs'
          congr 1; refine Finset.sup_congr rfl fun i _ => ?_
          change ‖((s i : ℂ) - (s₀ i : ℂ))‖₊ = ‖s i - s₀ i‖₊
          rw [← Complex.ofReal_sub, Complex.nnnorm_real]
        · have ht' : dist t t₀ < δ := Metric.mem_ball.mp ht
          change dist (t : ℂ) (t₀ : ℂ) < δ
          simpa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using ht'
      exact hRealSlice s hsB t htB (hB_sub hpB).2 (fun x => G (h4OfRealParamV1 (s, t), x))
        (hRecFull _ (hB_sub hpB).1).2.1
    have hΛ_B : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k => L p.1 p.2) B :=
      hΛ_an.mono fun p hp => (hB_sub hp).1
    have hΛ_eq : ∀ p ∈ B, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) := by
      have h1 := hIdBall (fun p => L p.1 p.2) (fun p => star (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))
        hΛ_B (hSchwarzB _ hΛ_B) fun s hs t ht => by
          rw [s31a_h4ConjParam_ofReal]
          exact (hRealPt s hs t ht).1.symm
      intro p hp
      have := congrArg star (h1 p hp)
      simpa using this.symm
    refine ⟨δ, hδ, hB_sub, hB_sym, fun p hp => ⟨hΛ_eq p hp, fun r => ?_⟩⟩
    have hUp_an : ∀ a' j : ℕ, AnalyticOnNhd ℂ (fun q =>
        residuePlusComp r (germPlusRecord (L q.1 q.2) (fun x => G (q, x)) r) a' j) B :=
      fun a' j => (hCompAn r a' j).1.mono fun q hq => (hB_sub hq).1
    have hUm_an : ∀ a' j : ℕ, AnalyticOnNhd ℂ (fun q =>
        residueMinusComp r (germMinusRecord (L q.1 q.2) (fun x => G (q, x)) r) a' j) B :=
      fun a' j => (hCompAn r a' j).2.mono fun q hq => (hB_sub hq).1
    have hCompEq (a' : Fin (r + 4 + 1)) (j : Fin (r + 1)) :
        Spinor.mixedComponent ℂ r (r + 4) j a'
            (germMinusRecord (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (fun x => G (h4ConjParamV1 p, x)) r) =
          star (Spinor.mixedComponent ℂ (r + 4) r a' j
            (germPlusRecord (L p.1 p.2) (fun x => G (p, x)) r)) := by
      have h1 := hIdBall
        (fun q => residueMinusComp r (germMinusRecord (L q.1 q.2) (fun x => G (q, x)) r) j.1 a'.1)
        (fun q => star (residuePlusComp r (germPlusRecord (L (h4ConjParamV1 q).1 (h4ConjParamV1 q).2)
          (fun x => G (h4ConjParamV1 q, x)) r) a'.1 j.1))
        (hUm_an j.1 a'.1) (hSchwarzB _ (hUp_an a'.1 j.1)) fun s hs t ht => by
          rw [s31a_h4ConjParam_ofReal]
          have hUm := (hRealPt s hs t ht).2 r
          have ha' : a'.1 ≤ r + 4 := Nat.le_of_lt_succ a'.2
          have hj : j.1 ≤ r := Nat.le_of_lt_succ j.2
          simp only [residueMinusComp, residuePlusComp, hj, ha', and_self, dite_true, hUm]
          exact h84r.2.1 r _ j a'
      have h2 := h1 (h4ConjParamV1 p) (hB_sym p hp)
      rw [s31a_h4ConjParam_invol] at h2
      have ha' : a'.1 ≤ r + 4 := Nat.le_of_lt_succ a'.2
      have hj : j.1 ≤ r := Nat.le_of_lt_succ j.2
      simpa only [residueMinusComp, residuePlusComp, hj, ha', and_self, dite_true] using h2
    have hUm_eq : germMinusRecord (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (fun x => G (h4ConjParamV1 p, x)) r =
        recordConjMinus r (germPlusRecord (L p.1 p.2) (fun x => G (p, x)) r) := by
      apply Spinor.mixedComponent_ext
      intro j a'
      rw [hCompEq a' j, h84r.2.1]
    have hCompEqP (a' : Fin (r + 4 + 1)) (j : Fin (r + 1)) :
        Spinor.mixedComponent ℂ (r + 4) r a' j
            (germPlusRecord (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (fun x => G (h4ConjParamV1 p, x)) r) =
          star (Spinor.mixedComponent ℂ r (r + 4) j a'
            (germMinusRecord (L p.1 p.2) (fun x => G (p, x)) r)) := by
      have h1 := hIdBall
        (fun q => residuePlusComp r (germPlusRecord (L q.1 q.2) (fun x => G (q, x)) r) a'.1 j.1)
        (fun q => star (residueMinusComp r (germMinusRecord (L (h4ConjParamV1 q).1 (h4ConjParamV1 q).2)
          (fun x => G (h4ConjParamV1 q, x)) r) j.1 a'.1))
        (hUp_an a'.1 j.1) (hSchwarzB _ (hUm_an j.1 a'.1)) fun s hs t ht => by
          rw [s31a_h4ConjParam_ofReal]
          have hUm := (hRealPt s hs t ht).2 r
          have ha' : a'.1 ≤ r + 4 := Nat.le_of_lt_succ a'.2
          have hj : j.1 ≤ r := Nat.le_of_lt_succ j.2
          simp only [residueMinusComp, residuePlusComp, hj, ha', and_self, dite_true, hUm]
          rw [h84r.2.1, star_star]
      have h2 := h1 (h4ConjParamV1 p) (hB_sym p hp)
      rw [s31a_h4ConjParam_invol] at h2
      have ha' : a'.1 ≤ r + 4 := Nat.le_of_lt_succ a'.2
      have hj : j.1 ≤ r := Nat.le_of_lt_succ j.2
      simpa only [residueMinusComp, residuePlusComp, hj, ha', and_self, dite_true] using h2
    have hUp_eq : germPlusRecord (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) (fun x => G (h4ConjParamV1 p, x)) r =
        recordConjPlus r (germMinusRecord (L p.1 p.2) (fun x => G (p, x)) r) := by
      apply Spinor.mixedComponent_ext
      intro a' j
      rw [hCompEqP a' j, h84r.1]
    exact ⟨hUp_eq, hUm_eq⟩
  let Ω₀ : Set (H1PassiveParameterV1 k) :=
    ⋃ p₀ : K_R, Metric.ball p₀.1 (hBall_ex p₀.1 p₀.2).choose
  refine ⟨Ω₀, hKR_comp, hKR_ne, hKR_sub_ret, hKR_sym,
    isOpen_iUnion fun p₀ => Metric.isOpen_ball,
    fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hBall_ex p hp).choose_spec.1⟩,
    iUnion_subset fun p₀ => (hBall_ex p₀.1 p₀.2).choose_spec.2.1.trans inter_subset_right,
    fun p hp => by
      obtain ⟨p₀, hp₀⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨p₀, (hBall_ex p₀.1 p₀.2).choose_spec.2.2.1 p hp₀⟩,
    fun p hp => ?_⟩
  obtain ⟨p₀, hp₀⟩ := mem_iUnion.mp hp
  have hsp := (hBall_ex p₀.1 p₀.2).choose_spec
  have hpΩ : p ∈ Ω := (hsp.2.1 hp₀).1
  have hpbarΩ : h4ConjParamV1 p ∈ Ω := (hsp.2.1 (hsp.2.2.1 p hp₀)).1
  have hEq := hsp.2.2.2 p hp₀
  refine ⟨hEq.1, fun g gbar hg hgbar r => ?_⟩
  have hGg : (fun x => G (p, x)) =ᶠ[𝓝 (0 : MPt)] g := (hRecFull p hpΩ).2.2.2 g hg
  have hGgb : (fun x => G (h4ConjParamV1 p, x)) =ᶠ[𝓝 (0 : MPt)] gbar :=
    (hRecFull (h4ConjParamV1 p) hpbarΩ).2.2.2 gbar hgbar
  have hr1 := h84c.2.2.2.2.2.2.2.2.1 (L p.1 p.2) _ _ hGg r
  have hr2 := h84c.2.2.2.2.2.2.2.2.1 (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) _ _ hGgb r
  rw [← hr1.1, ← hr1.2, ← hr2.1, ← hr2.2]
  exact hEq.2 r

/-! ### Section 3: Part 2 — Cone Flat `f₁`, Decoded `G`, Symmetric Normal `gN`, & `(φ_exp, ψ_exp)` -/

private lemma s31a_glue_exp_inv {k : ℕ}
    {K_sym Ω_mid C_mid : Set (H1PassiveParameterV1 k)} {ρ₁ : ℝ}
    {φ_exp : H1PassiveParameterV1 k × Point → Point}
    (hK_comp : IsCompact K_sym) (hK_sym : ∀ p ∈ K_sym, h4ConjParamV1 p ∈ K_sym)
    (hΩ_mid_open : IsOpen Ω_mid) (hK_Ω_mid : K_sym ⊆ Ω_mid)
    (hC_mid_comp : IsCompact C_mid) (hcl_mid_sub : closure Ω_mid ⊆ C_mid)
    (hρ₁_pos : 0 < ρ₁)
    (hφ_an : AnalyticOnNhd ℂ φ_exp (Ω_mid ×ˢ Metric.ball (0 : Point) ρ₁))
    (hφ_spec : ∀ p ∈ Ω_mid,
      φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      AnalyticAt ℂ (fun x => φ_exp (p, x)) 0) :
    ∃ (Ω_cov : Set (H1PassiveParameterV1 k)) (ρ_N : ℝ) (ψ_exp : H1PassiveParameterV1 k × Point → Point),
      IsOpen Ω_cov ∧ K_sym ⊆ Ω_cov ∧ Ω_cov ⊆ Ω_mid ∧
      IsCompact (closure Ω_cov) ∧ (∀ p ∈ Ω_cov, h4ConjParamV1 p ∈ Ω_cov) ∧
      0 < ρ_N ∧ ρ_N ≤ ρ₁ ∧
      AnalyticOnNhd ℂ ψ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) ∧
      ∀ p ∈ Ω_cov,
        ψ_exp (p, 0) = 0 ∧
        HasFDerivAt (fun y => ψ_exp (p, y)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        (fun x => ψ_exp (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id ∧
        (fun y => φ_exp (p, ψ_exp (p, y))) =ᶠ[𝓝 (0 : Point)] id := by
  classical
  let Φ : H1PassiveParameterV1 k × Point → H1PassiveParameterV1 k × Point :=
    fun q => (q.1, φ_exp q)
  have hLocInv : ∀ p₀ ∈ K_sym, ∃ (δ ρ : ℝ) (ψ : H1PassiveParameterV1 k × Point → Point),
      0 < δ ∧ 0 < ρ ∧ ρ ≤ ρ₁ ∧
      Metric.ball p₀ δ ⊆ Ω_mid ∧
      AnalyticOnNhd ℂ ψ (Metric.ball p₀ δ ×ˢ Metric.ball (0 : Point) ρ) ∧
      ∀ p ∈ Metric.ball p₀ δ,
        ψ (p, 0) = 0 ∧
        (∀ y ∈ Metric.ball (0 : Point) ρ, ψ (p, y) ∈ Metric.ball (0 : Point) ρ₁ ∧ φ_exp (p, ψ (p, y)) = y) ∧
        (fun x => ψ (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id := by
    intro p₀ hp₀
    have hp₀M : p₀ ∈ Ω_mid := hK_Ω_mid hp₀
    have hΦ_an : AnalyticAt ℂ Φ (p₀, 0) :=
      analyticAt_fst.prod (hφ_an (p₀, 0) ⟨hp₀M, Metric.mem_ball_self hρ₁_pos⟩)
    have hφ_fderiv : HasFDerivAt φ_exp (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) Point) (p₀, 0) := by
      have hd := (hφ_an (p₀, 0) ⟨hp₀M, Metric.mem_ball_self hρ₁_pos⟩).differentiableAt.hasFDerivAt
      have hfst : (fderiv ℂ φ_exp (p₀, 0)).comp (ContinuousLinearMap.inl ℂ (H1PassiveParameterV1 k) Point) = 0 := by
        have hcomp := hd.comp p₀ (hasFDerivAt_prodMk_left (𝕜 := ℂ) p₀ (0 : Point))
        have hconst : (fun p : H1PassiveParameterV1 k => φ_exp (p, 0)) =ᶠ[𝓝 p₀] fun _ => (0 : Point) :=
          Filter.eventually_of_mem (hΩ_mid_open.mem_nhds hp₀M) fun p hp => (hφ_spec p hp).1
        have h0 := (hasFDerivAt_const (𝕜 := ℂ) (0 : Point) p₀).congr_of_eventuallyEq hconst
        rw [← hd.fderiv]; exact hcomp.unique h0
      have hsnd : (fderiv ℂ φ_exp (p₀, 0)).comp (ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) Point) =
          ContinuousLinearMap.id ℂ Point := by
        have hcomp := hd.comp (0 : Point) (hasFDerivAt_prodMk_right (𝕜 := ℂ) p₀ (0 : Point))
        rw [← hd.fderiv]; exact hcomp.unique (hφ_spec p₀ hp₀M).2.1
      have hEqL : fderiv ℂ φ_exp (p₀, 0) = ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) Point := by
        refine ContinuousLinearMap.ext fun v => ?_
        have hv : v = ContinuousLinearMap.inl ℂ _ _ v.1 + ContinuousLinearMap.inr ℂ _ _ v.2 := by
          ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add]
        have h1 := congrArg (fun L : H1PassiveParameterV1 k →L[ℂ] Point => L v.1) hfst
        have h2 := congrArg (fun L : Point →L[ℂ] Point => L v.2) hsnd
        simpa using congrArg₂ (· + ·) h1 h2
      rwa [← hEqL, hd.fderiv]
    let eId : (H1PassiveParameterV1 k × Point) ≃L[ℂ] (H1PassiveParameterV1 k × Point) :=
      ContinuousLinearEquiv.refl ℂ (H1PassiveParameterV1 k × Point)
    have hΦ_der : HasFDerivAt Φ (eId : (H1PassiveParameterV1 k × Point) →L[ℂ] (H1PassiveParameterV1 k × Point)) (p₀, 0) := by
      simpa [eId] using hasFDerivAt_fst.prodMk hφ_fderiv
    have hStrict : HasStrictFDerivAt Φ (eId : (H1PassiveParameterV1 k × Point) →L[ℂ] (H1PassiveParameterV1 k × Point)) (p₀, 0) := by
      simpa only [hΦ_der.fderiv] using hΦ_an.hasStrictFDerivAt
    let e := hStrict.toOpenPartialHomeomorph Φ
    have hsrc : (p₀, (0 : Point)) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
    have he0 : e (p₀, 0) = (p₀, 0) := Prod.ext rfl (hφ_spec p₀ hp₀M).1
    have hinv_an : AnalyticAt ℂ e.symm (p₀, 0) := by
      rw [← he0]; exact e.analyticAt_symm' hsrc hΦ_an hStrict.hasFDerivAt.fderiv
    have hEv : ∀ᶠ q in 𝓝 (p₀, (0 : Point)),
        q.1 ∈ Ω_mid ∧ q ∈ e.target ∧ AnalyticAt ℂ e.symm q ∧
        (e.symm q).2 ∈ Metric.ball (0 : Point) ρ₁ ∧ (q.1, (0 : Point)) ∈ e.source := by
      have h1 : ∀ᶠ q : H1PassiveParameterV1 k × Point in 𝓝 (p₀, 0), q.1 ∈ Ω_mid :=
        continuous_fst.continuousAt.preimage_mem_nhds (hΩ_mid_open.mem_nhds hp₀M)
      have h2 : ∀ᶠ q in 𝓝 (p₀, (0 : Point)), q ∈ e.target := by
        rw [← he0]; exact e.open_target.mem_nhds (e.map_source hsrc)
      have h3 := hinv_an.eventually_analyticAt
      have h4 : ∀ᶠ q in 𝓝 (p₀, (0 : Point)), (e.symm q).2 ∈ Metric.ball (0 : Point) ρ₁ := by
        have hcont : ContinuousAt (fun q => (e.symm q).2) (p₀, 0) :=
          continuous_snd.continuousAt.comp hinv_an.continuousAt
        have hval : (e.symm (p₀, 0)).2 = 0 := by
          have := e.left_inv hsrc; rw [he0] at this; exact congrArg Prod.snd this
        exact hcont.preimage_mem_nhds (by rw [hval]; exact Metric.ball_mem_nhds 0 hρ₁_pos)
      have h5 : ∀ᶠ q : H1PassiveParameterV1 k × Point in 𝓝 (p₀, 0), (q.1, (0 : Point)) ∈ e.source :=
        (continuous_fst.prodMk continuous_const).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      exact h1.and (h2.and (h3.and (h4.and h5)))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hEv
    let δ : ℝ := ε / 2
    let ρ : ℝ := min (ε / 2) ρ₁
    have hδ : 0 < δ := half_pos hε
    have hρ : 0 < ρ := lt_min (half_pos hε) hρ₁_pos
    have hIn : ∀ q ∈ Metric.ball p₀ δ ×ˢ Metric.ball (0 : Point) ρ, dist q (p₀, 0) < ε := fun q hq => by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (by dsimp [δ]; linarith),
        lt_of_lt_of_le (Metric.mem_ball.mp hq.2) ((min_le_left (ε / 2) ρ₁).trans (by linarith))⟩
    refine ⟨δ, ρ, fun q => (e.symm q).2, hδ, hρ, min_le_right _ _,
      fun p hp => (hball (hIn (p, 0) ⟨hp, Metric.mem_ball_self hρ⟩)).1,
      fun q hq => analyticAt_snd.comp_of_eq (hball (hIn q hq)).2.2.1 rfl,
      fun p hp => ?_⟩
    have hp0_src : (p, (0 : Point)) ∈ e.source := (hball (hIn (p, 0) ⟨hp, Metric.mem_ball_self hρ⟩)).2.2.2.2
    have hp0_eq : e (p, 0) = (p, 0) := Prod.ext rfl (hφ_spec p (hball (hIn (p, 0) ⟨hp, Metric.mem_ball_self hρ⟩)).1).1
    have hψ0 : (e.symm (p, 0)).2 = 0 := by
      have := e.left_inv hp0_src; rw [hp0_eq] at this; exact congrArg Prod.snd this
    refine ⟨hψ0, fun y hy => ?_, ?_⟩
    · have hq := hball (hIn (p, y) ⟨hp, hy⟩)
      have hrt : Φ (e.symm (p, y)) = (p, y) := e.right_inv hq.2.1
      have h1 : (e.symm (p, y)).1 = p := congrArg Prod.fst hrt
      have h2 : φ_exp (e.symm (p, y)) = y := congrArg Prod.snd hrt
      refine ⟨hq.2.2.2.1, ?_⟩
      calc φ_exp (p, (e.symm (p, y)).2)
          = φ_exp ((e.symm (p, y)).1, (e.symm (p, y)).2) := by rw [h1]
        _ = y := h2
    · filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hp0_src)] with x hx
      exact congrArg Prod.snd (e.left_inv hx)
  obtain ⟨s_inv_set, hs_inv_sub, hs_inv_fin, hs_inv_cov⟩ := hK_comp.elim_finite_subcover_image
    (c := fun p => if h : p ∈ K_sym then Metric.ball p ((hLocInv p h).choose / 2) else ∅)
    (fun p hp => by simp only [hp, dite_true]; exact Metric.isOpen_ball)
    (fun p hp => mem_biUnion hp (by simp only [hp, dite_true]; exact Metric.mem_ball_self (half_pos (hLocInv p hp).choose_spec.choose_spec.choose_spec.1)))
  let s_inv : Finset (H1PassiveParameterV1 k) := hs_inv_fin.toFinset
  let s_sym : Finset (H1PassiveParameterV1 k) := s_inv ∪ s_inv.image h4ConjParamV1
  have hs_sym_sub : ∀ p ∈ s_sym, p ∈ K_sym := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · exact hs_inv_sub (hs_inv_fin.mem_toFinset.mp h)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact hK_sym q (hs_inv_sub (hs_inv_fin.mem_toFinset.mp hq))
  let δ_i (p : H1PassiveParameterV1 k) : ℝ :=
    if h : p ∈ K_sym then (hLocInv p h).choose / 2 else 0
  let ρ_i (p : H1PassiveParameterV1 k) : ℝ :=
    if h : p ∈ K_sym then (hLocInv p h).choose_spec.choose else 1
  let ψ_i (p : H1PassiveParameterV1 k) : H1PassiveParameterV1 k × Point → Point :=
    if h : p ∈ K_sym then (hLocInv p h).choose_spec.choose_spec.choose else fun _ => 0
  let Ω_cov : Set (H1PassiveParameterV1 k) :=
    (⋃ p ∈ s_sym, Metric.ball p (δ_i p)) ∩
      h4ConjParamV1 ⁻¹' (⋃ p ∈ s_sym, Metric.ball p (δ_i p))
  have hΩ_cov_open : IsOpen Ω_cov :=
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball).inter
      ((isOpen_biUnion fun _ _ => Metric.isOpen_ball).preimage s31a_h4ConjParam_continuous)
  have hK_Ω_cov : K_sym ⊆ Ω_cov := by
    have hK_un : K_sym ⊆ ⋃ p ∈ s_sym, Metric.ball p (δ_i p) := fun p hp => by
      obtain ⟨q, hqs_set, hpq⟩ := mem_iUnion₂.mp (hs_inv_cov hp)
      have hqs : q ∈ s_inv := hs_inv_fin.mem_toFinset.mpr hqs_set
      have hqK : q ∈ K_sym := hs_inv_sub hqs_set
      simp only [hqK, dite_true] at hpq
      exact mem_biUnion (Finset.mem_union_left _ hqs) (by simpa [δ_i, hqK] using hpq)
    exact fun p hp => ⟨hK_un hp, hK_un (hK_sym p hp)⟩
  have hΩ_cov_sym : ∀ p ∈ Ω_cov, h4ConjParamV1 p ∈ Ω_cov := fun p ⟨h1, h2⟩ =>
    ⟨h2, Set.mem_preimage.mpr (by rw [s31a_h4ConjParam_invol]; exact h1)⟩
  have hΩ_cov_mid : Ω_cov ⊆ Ω_mid := fun p hp => by
    obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp hp.1
    have hqK : q ∈ K_sym := hs_sym_sub q hqs
    have hsp := (hLocInv q hqK).choose_spec.choose_spec.choose_spec
    simp only [δ_i, hqK, dite_true] at hpq
    exact hsp.2.2.2.1 (Metric.ball_subset_ball (half_le_self hsp.1.le) hpq)
  have hΩ_cov_comp : IsCompact (closure Ω_cov) :=
    hC_mid_comp.of_isClosed_subset isClosed_closure ((closure_mono hΩ_cov_mid).trans hcl_mid_sub)
  let ρ_N : ℝ := s_sym.fold min ρ₁ ρ_i
  have hρ_N_pos : 0 < ρ_N := by
    have hfold : ∀ (s : Finset (H1PassiveParameterV1 k)), (∀ p ∈ s, 0 < ρ_i p) → 0 < s.fold min ρ₁ ρ_i := by
      intro s
      refine Finset.induction_on s (fun _ => hρ₁_pos) fun a s _ ih hs => ?_
      rw [Finset.fold_insert_idem]
      exact lt_min (hs a (Finset.mem_insert_self a s)) (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))
    refine hfold s_sym fun q hqs => ?_
    have hqK : q ∈ K_sym := hs_sym_sub q hqs
    simp only [ρ_i, hqK, dite_true]
    exact (hLocInv q hqK).choose_spec.choose_spec.choose_spec.2.1
  have hρ_N_le_ρ₁ : ρ_N ≤ ρ₁ := by
    have hfold : ∀ (s : Finset (H1PassiveParameterV1 k)), s.fold min ρ₁ ρ_i ≤ ρ₁ := fun s =>
      Finset.induction_on s le_rfl fun a s _ ih => by rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact hfold s_sym
  have hρ_N_le_i : ∀ q ∈ s_sym, ρ_N ≤ ρ_i q := fun q hqs => by
    have hfold : ∀ (s : Finset (H1PassiveParameterV1 k)), q ∈ s → s.fold min ρ₁ ρ_i ≤ ρ_i q := fun s =>
      Finset.induction_on s (fun h => absurd h (Finset.notMem_empty q)) fun a s _ ih h => by
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih h')
    exact hfold s_sym hqs
  have hψ_agree : ∀ q₁ ∈ s_sym, ∀ q₂ ∈ s_sym, ∀ p,
      p ∈ Metric.ball q₁ (δ_i q₁) → p ∈ Metric.ball q₂ (δ_i q₂) →
      ∀ y ∈ Metric.ball (0 : Point) ρ_N, ψ_i q₁ (p, y) = ψ_i q₂ (p, y) := by
    intro q₁ hq₁ q₂ hq₂ p hp₁ hp₂ y hy
    have hK₁ : q₁ ∈ K_sym := hs_sym_sub q₁ hq₁
    have hK₂ : q₂ ∈ K_sym := hs_sym_sub q₂ hq₂
    have hsp₁ := (hLocInv q₁ hK₁).choose_spec.choose_spec.choose_spec
    have hsp₂ := (hLocInv q₂ hK₂).choose_spec.choose_spec.choose_spec
    have hp₁' : p ∈ Metric.ball q₁ (hLocInv q₁ hK₁).choose :=
      Metric.ball_subset_ball (half_le_self hsp₁.1.le) (by simpa [δ_i, hK₁] using hp₁)
    have hp₂' : p ∈ Metric.ball q₂ (hLocInv q₂ hK₂).choose :=
      Metric.ball_subset_ball (half_le_self hsp₂.1.le) (by simpa [δ_i, hK₂] using hp₂)
    have hAn₁ : AnalyticOnNhd ℂ (fun z => ψ_i q₁ (p, z)) (Metric.ball 0 ρ_N) := fun z hz => by
      simp only [ψ_i, hK₁, dite_true]
      exact (hsp₁.2.2.2.2.1 (p, z) ⟨hp₁', Metric.ball_subset_ball (by simpa [ρ_i, hK₁] using hρ_N_le_i q₁ hq₁) hz⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
    have hAn₂ : AnalyticOnNhd ℂ (fun z => ψ_i q₂ (p, z)) (Metric.ball 0 ρ_N) := fun z hz => by
      simp only [ψ_i, hK₂, dite_true]
      exact (hsp₂.2.2.2.2.1 (p, z) ⟨hp₂', Metric.ball_subset_ball (by simpa [ρ_i, hK₂] using hρ_N_le_i q₂ hq₂) hz⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
    have hGerm : (fun z => ψ_i q₁ (p, z)) =ᶠ[𝓝 (0 : Point)] (fun z => ψ_i q₂ (p, z)) := by
      have hleft₁ := (hsp₁.2.2.2.2.2 p hp₁').2.2
      have hright₂ : ∀ᶠ z in 𝓝 (0 : Point), φ_exp (p, ψ_i q₂ (p, z)) = z := by
        filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ_N_pos] with z hz
        simp only [ψ_i, hK₂, dite_true]
        exact ((hsp₂.2.2.2.2.2 p hp₂').2.1 z (Metric.ball_subset_ball (by simpa [ρ_i, hK₂] using hρ_N_le_i q₂ hq₂) hz)).2
      have hTend : Tendsto (fun z => ψ_i q₂ (p, z)) (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        have h0 : ψ_i q₂ (p, 0) = 0 := by simp only [ψ_i, hK₂, dite_true]; exact (hsp₂.2.2.2.2.2 p hp₂').1
        simpa only [h0] using (hAn₂ 0 (Metric.mem_ball_self hρ_N_pos)).continuousAt.tendsto
      filter_upwards [hleft₁.comp_tendsto hTend, hright₂] with z hz₁ hz₂
      simp only [ψ_i, hK₁, dite_true, Function.comp_apply, id_eq] at hz₁ ⊢
      have hz₁' : (hLocInv q₁ hK₁).choose_spec.choose_spec.choose (p, φ_exp (p, ψ_i q₂ (p, z))) = ψ_i q₂ (p, z) := hz₁
      rwa [hz₂] at hz₁'
    exact hAn₁.eqOn_of_preconnected_of_eventuallyEq hAn₂ (convex_ball 0 ρ_N).isPreconnected
      (Metric.mem_ball_self hρ_N_pos) hGerm hy
  let ψ_exp : H1PassiveParameterV1 k × Point → Point := fun q =>
    if h : ∃ p₀ ∈ s_sym, q.1 ∈ Metric.ball p₀ (δ_i p₀) then ψ_i h.choose q else 0
  have hψ_eq_local : ∀ q₀ ∈ s_sym, ∀ p ∈ Metric.ball q₀ (δ_i q₀), ∀ y ∈ Metric.ball (0 : Point) ρ_N,
      ψ_exp (p, y) = ψ_i q₀ (p, y) := fun q₀ hq₀ p hp y hy => by
    have hex : ∃ p₀ ∈ s_sym, p ∈ Metric.ball p₀ (δ_i p₀) := ⟨q₀, hq₀, hp⟩
    simp only [ψ_exp, hex, dite_true]
    exact hψ_agree hex.choose hex.choose_spec.1 q₀ hq₀ p hex.choose_spec.2 hp y hy
  have hψ_an : AnalyticOnNhd ℂ ψ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) := fun q hq => by
    obtain ⟨q₀, hq₀, hpq₀⟩ := mem_iUnion₂.mp hq.1.1
    have hK₀ : q₀ ∈ K_sym := hs_sym_sub q₀ hq₀
    have hsp₀ := (hLocInv q₀ hK₀).choose_spec.choose_spec.choose_spec
    have hAn₀ : AnalyticAt ℂ (ψ_i q₀) q := by
      simp only [ψ_i, hK₀, dite_true]
      exact hsp₀.2.2.2.2.1 q
        ⟨Metric.ball_subset_ball (half_le_self hsp₀.1.le) (by simpa [δ_i, hK₀] using hpq₀),
         Metric.ball_subset_ball (by simpa [ρ_i, hK₀] using hρ_N_le_i q₀ hq₀) hq.2⟩
    refine hAn₀.congr ?_
    filter_upwards [(Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hpq₀, hq.2⟩] with u hu
    exact (hψ_eq_local q₀ hq₀ u.1 hu.1 u.2 hu.2).symm
  refine ⟨Ω_cov, ρ_N, ψ_exp, hΩ_cov_open, hK_Ω_cov, hΩ_cov_mid, hΩ_cov_comp, hΩ_cov_sym,
    hρ_N_pos, hρ_N_le_ρ₁, hψ_an, fun p hp => ?_⟩
  have hpm : p ∈ Ω_mid := hΩ_cov_mid hp
  obtain ⟨q₀, hq₀, hpq₀⟩ := mem_iUnion₂.mp hp.1
  have hK₀ : q₀ ∈ K_sym := hs_sym_sub q₀ hq₀
  have hsp₀ := (hLocInv q₀ hK₀).choose_spec.choose_spec.choose_spec
  have hpq₀' : p ∈ Metric.ball q₀ (hLocInv q₀ hK₀).choose :=
    Metric.ball_subset_ball (half_le_self hsp₀.1.le) (by simpa [δ_i, hK₀] using hpq₀)
  have hψ0 : ψ_exp (p, 0) = 0 := by
    rw [hψ_eq_local q₀ hq₀ p hpq₀ 0 (Metric.mem_ball_self hρ_N_pos)]
    simp only [ψ_i, hK₀, dite_true]; exact (hsp₀.2.2.2.2.2 p hpq₀').1
  have hψ_an0 : AnalyticAt ℂ (fun y => ψ_exp (p, y)) 0 :=
    (hψ_an (p, 0) ⟨hp, Metric.mem_ball_self hρ_N_pos⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hright : (fun y : Point => φ_exp (p, ψ_exp (p, y))) =ᶠ[𝓝 (0 : Point)] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ_N_pos] with y hy
    rw [hψ_eq_local q₀ hq₀ p hpq₀ y hy]
    simp only [ψ_i, hK₀, dite_true]
    exact ((hsp₀.2.2.2.2.2 p hpq₀').2.1 y (Metric.ball_subset_ball (by simpa [ρ_i, hK₀] using hρ_N_le_i q₀ hq₀) hy)).2
  have hleft : (fun x : Point => ψ_exp (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id := by
    have hφ0_cont : Tendsto (fun x => φ_exp (p, x)) (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
      simpa only [(hφ_spec p hpm).1] using (hφ_spec p hpm).2.2.continuousAt.tendsto
    filter_upwards [(hsp₀.2.2.2.2.2 p hpq₀').2.2,
      hφ0_cont.eventually (Metric.ball_mem_nhds (0 : Point) hρ_N_pos)] with x hx₁ hx₂
    rw [hψ_eq_local q₀ hq₀ p hpq₀ (φ_exp (p, x)) hx₂]
    simpa only [ψ_i, hK₀, dite_true] using hx₁
  have hψ_der : HasFDerivAt (fun y => ψ_exp (p, y)) (ContinuousLinearMap.id ℂ Point) 0 := by
    have hφD : HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) (ψ_exp (p, 0)) := by
      rw [hψ0]; exact (hφ_spec p hpm).2.1
    have hcomp := hφD.comp 0 hψ_an0.differentiableAt.hasFDerivAt
    have hEq : fderiv ℂ (fun y => ψ_exp (p, y)) 0 = ContinuousLinearMap.id ℂ Point := by
      calc fderiv ℂ (fun y => ψ_exp (p, y)) 0
          = (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ (fun y => ψ_exp (p, y)) 0) :=
              ContinuousLinearMap.ext fun _ => rfl
        _ = fderiv ℂ (fun y => φ_exp (p, ψ_exp (p, y))) 0 := hcomp.fderiv.symm
        _ = fderiv ℂ id 0 := hright.fderiv_eq
        _ = ContinuousLinearMap.id ℂ Point := (hasFDerivAt_id (0 : Point)).fderiv
    rw [← hEq]; exact hψ_an0.differentiableAt.hasFDerivAt
  exact ⟨hψ0, hψ_der, hleft, hright⟩

private lemma s31a_part2
    (hCone : T_h_4c2c_retained_analytic_cone_flat_v1)
    (hBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (hExpJ : T_4_1_family_exponential_joint)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (h84c : T_8_4_conj_holomorphic)
    (hA4 : T_a_4_formal_marked_normal_uniqueness)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K_sym Ω₀ : Set (H1PassiveParameterV1 k))
    (hPair : IsPairedLorentzCompatibleOpFamilyV1Projective F K_sym Ω₀) :
    let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
      fun w => (O w.1.1 w.1.2).coneLocSys w.2
    let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
    let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
    ∃ (P_open : Set (H1PassivePointV1 k))
      (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (Ω_cov : Set (H1PassiveParameterV1 k)) (r_G ρ_N B_N : ℝ)
      (G gN : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
      (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point),
      IsOpen P_open ∧ F.base.pointCore ⊆ P_open ∧ P_open ⊆ F.skyParent ∧
      H1RelativeContactSkyCoordinatesV1 F.param P_open
        (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O) ∧
      Ω_cov ×ˢ Metric.ball (0 : Point) r_G ⊆ P_open ∧
      IsOpen S₁ ∧ F.base.pointCore ⊆ S₁ ∧ h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ ∧
      (∀ w ∈ S₁, (∃ c : α, w ∈ F.base.rootAtlas.X c) →
        ∀ I z, z ∈ f1SkyConeSlitDom I →
          (e₁ w / F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt) *
            F.base.rootAtlas.flat w I z = f₁ w I z) ∧
      IsOpen Ω_cov ∧ K_sym ⊆ Ω_cov ∧ Ω_cov ⊆ Ω₀ ∧ IsCompact (closure Ω_cov) ∧
      (∀ p ∈ Ω_cov, h4ConjParamV1 p ∈ Ω_cov) ∧
      0 < r_G ∧ 0 < ρ_N ∧ 0 < B_N ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k => L p.1 p.2) Ω_cov ∧
      (∀ j l : Index,
        AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => G q j l)
          (Ω_cov ×ˢ Metric.ball (0 : Point) r_G)) ∧
      (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) r_G,
        (G q).det ≠ 0 ∧ ∀ j l : Index, G q j l = G q l j) ∧
      (∀ p ∈ Ω_cov,
        G (p, 0) = FixedTangent.metric ∧
        CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x : Point => G (p, x)) ∧
        IsMarkedEinsteinGerm (L p.1 p.2) (fun x : Point => G (p, x)) ∧
        ∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g' →
          (fun x : Point => G (p, x)) =ᶠ[𝓝 (0 : Point)] g') ∧
      (∀ j l : Index,
        AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × Point => gN q j l)
          (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N)) ∧
      (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N,
        (∀ j l : Index, gN q j l = gN q l j) ∧ (gN q).det ≠ 0 ∧
        ∀ j l : Index, ‖gN q j l‖ ≤ B_N ∧ ‖(gN q)⁻¹ j l‖ ≤ B_N) ∧
      AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) ∧
      AnalyticOnNhd ℂ ψ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) ∧
      (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N, φ_exp q ∈ Metric.ball (0 : Point) r_G) ∧
      (∀ p ∈ Ω_cov,
        let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
        let Λ_p : ℂ := L p.1 p.2
        gN (p, 0) = FixedTangent.metric ∧
        IsMarkedNormalEinsteinOn Λ_p (fun x : Point => gN (p, x)) ρ_N ∧
        IsMarkedEinsteinGerm Λ_p (fun x : Point => gN (p, x)) ∧
        φ_exp (p, 0) = 0 ∧
        HasFDerivAt (fun x : Point => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        ψ_exp (p, 0) = 0 ∧
        HasFDerivAt (fun y : Point => ψ_exp (p, y)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        IsFixedMarkIsometryVia (fun x : Point => φ_exp (p, x))
          (fun x : Point => gN (p, x)) (fun x : Point => G (p, x)) ∧
        IsFixedMarkIsometryVia (fun y : Point => ψ_exp (p, y))
          (fun x : Point => G (p, x)) (fun x : Point => gN (p, x)) ∧
        (fun x : Point => ψ_exp (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id ∧
        (fun y : Point => φ_exp (p, ψ_exp (p, y))) =ᶠ[𝓝 (0 : Point)] id ∧
        ∀ x ∈ Metric.ball (0 : Point) ρ_N,
          gN (pbar, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN (p, x))) := by
  classical
  obtain ⟨hK_comp, _, hK_ret, hK_sym, hΩ₀_open, hKΩ₀, _, _, hPairRec⟩ := hPair
  let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
    fun w => (O w.1.1 w.1.2).coneLocSys w.2
  let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
  let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
  have he₁_ne : ∀ w ∈ F.base.pointCore, e₁ w ≠ 0 := by
    obtain ⟨lo, _, hlo, _, hbd⟩ := F.base.coneVector_margins
    intro w hw h0
    have := (hbd w hw).1
    dsimp only [e₁] at h0
    rw [h0, norm_zero] at this
    linarith
  obtain ⟨hS₁_open, hCoreS₁, f₁, hf₁, hf₁_uniq⟩ :=
    hCone.1 F.base.pointParent F.base.pointCore g₁ e₁
      F.base.flat_transition_joint F.base.coneVector_joint F.base.pointCore_subset he₁_ne
  have hf₁_match : ∀ w ∈ S₁, (∃ c : α, w ∈ F.base.rootAtlas.X c) →
      ∀ I z, z ∈ f1SkyConeSlitDom I →
        (e₁ w / F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt) *
          F.base.rootAtlas.flat w I z = f₁ w I z := by
    intro w hw hX I z hz
    have hIso := F.base.rootAtlas.flat_iso w hX
    have hflat0 : F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt ≠ 0 :=
      hIso.2.1 ((false, false), false) f1CalibratedConePt s31a_calibratedPt_mem_slit
    let lam : ℂ := e₁ w / F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt
    have hlam0 : lam ≠ 0 := div_ne_zero hw.2 hflat0
    refine hf₁_uniq w hw (fun J u => lam * F.base.rootAtlas.flat w J u)
      ⟨fun J u hu => let ⟨r, hr, hLoc⟩ := hIso.1 J u hu; ⟨r, hr, fun y hy hd => congrArg (lam * ·) (hLoc y hy hd)⟩,
       fun J u hu => mul_ne_zero hlam0 (hIso.2.1 J u hu),
       fun J K u hu => by simpa [mul_assoc, mul_left_comm] using congrArg (lam * ·) (hIso.2.2 J K u hu)⟩
      (by dsimp [lam]; exact div_mul_cancel₀ (e₁ w) hflat0) I z hz
  obtain ⟨P_open, hP_open, hP_core, hP_sky, hRel, Ω₁, r_G, G, _, _,
      hΩ₁_open, hKΩ₁, _, hr_G, hU_sub, hG_an, hG_det, hΛ_an, hG_rec, _, _, _, _, _, _⟩ :=
    hBridge a Tin Rrad D L O sites F
  have hBall_mid : ∀ p ∈ K_sym, ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall p δ ⊆ Ω₁ ∩ Ω₀ ∧
      Metric.closedBall (h4ConjParamV1 p) δ ⊆ Ω₁ ∩ Ω₀ := fun p hp => by
    have hp1 : p ∈ Ω₁ ∩ Ω₀ := ⟨hKΩ₁ (hK_ret hp), hKΩ₀ hp⟩
    have hp2 : h4ConjParamV1 p ∈ Ω₁ ∩ Ω₀ := ⟨hKΩ₁ (hK_ret (hK_sym p hp)), hKΩ₀ (hK_sym p hp)⟩
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.isOpen_iff.mp (hΩ₁_open.inter hΩ₀_open) p hp1
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.mp (hΩ₁_open.inter hΩ₀_open) (h4ConjParamV1 p) hp2
    let δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, ?_, ?_⟩
    · exact (Metric.closedBall_subset_ball (by dsimp [δ]; linarith [min_le_left δ₁ δ₂])).trans h1
    · exact (Metric.closedBall_subset_ball (by dsimp [δ]; linarith [min_le_right δ₁ δ₂])).trans h2
  obtain ⟨s_mid_set, hs_mid_sub, hs_mid_fin, hs_mid_cov⟩ := hK_comp.elim_finite_subcover_image
    (c := fun p => if h : p ∈ K_sym then Metric.ball p ((hBall_mid p h).choose / 2) else ∅)
    (fun p hp => by simp only [hp, dite_true]; exact Metric.isOpen_ball)
    (fun p hp => mem_biUnion hp (by simp only [hp, dite_true]; exact Metric.mem_ball_self (half_pos (hBall_mid p hp).choose_spec.1)))
  let s_mid : Finset (H1PassiveParameterV1 k) := hs_mid_fin.toFinset
  have hs_mid_sub' : ∀ q ∈ s_mid, q ∈ K_sym := fun q hq => hs_mid_sub (hs_mid_fin.mem_toFinset.mp hq)
  let rad_mid : H1PassiveParameterV1 k → ℝ := fun p =>
    if h : p ∈ K_sym then (hBall_mid p h).choose / 2 else 0
  let Ω_mid : Set (H1PassiveParameterV1 k) :=
    (⋃ p ∈ s_mid, Metric.ball p (rad_mid p)) ∪ (⋃ p ∈ s_mid, Metric.ball (h4ConjParamV1 p) (rad_mid p))
  have hΩ_mid_open : IsOpen Ω_mid :=
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball).union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hK_Ω_mid : K_sym ⊆ Ω_mid := fun p hp => by
    obtain ⟨q, hqs_set, hpq⟩ := mem_iUnion₂.mp (hs_mid_cov hp)
    have hqs : q ∈ s_mid := hs_mid_fin.mem_toFinset.mpr hqs_set
    have hqK : q ∈ K_sym := hs_mid_sub hqs_set
    simp only [hqK, dite_true] at hpq
    exact Or.inl (mem_biUnion hqs (by simpa [rad_mid, hqK] using hpq))
  have hΩ_mid_sym : ∀ p ∈ Ω_mid, h4ConjParamV1 p ∈ Ω_mid := fun p hp => by
    rcases hp with h | h
    · obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp h
      exact Or.inr (mem_biUnion hqs (by simpa [Metric.mem_ball, s31a_h4ConjParam_dist] using hpq))
    · obtain ⟨q, hqs, hpq⟩ := mem_iUnion₂.mp h
      refine Or.inl (mem_biUnion hqs ?_)
      rw [Metric.mem_ball, ← s31a_h4ConjParam_dist, s31a_h4ConjParam_invol]
      exact hpq
  let C_mid : Set (H1PassiveParameterV1 k) :=
    (⋃ p ∈ s_mid, Metric.closedBall p (rad_mid p)) ∪
      (⋃ p ∈ s_mid, Metric.closedBall (h4ConjParamV1 p) (rad_mid p))
  have hC_mid_comp : IsCompact C_mid :=
    (s_mid.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).union
      (s_mid.isCompact_biUnion fun _ _ => isCompact_closedBall _ _)
  have hcl_mid_sub : closure Ω_mid ⊆ C_mid :=
    closure_minimal (union_subset_union
      (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
      (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)) hC_mid_comp.isClosed
  have hC_mid_in : C_mid ⊆ Ω₁ ∩ Ω₀ := by
    refine union_subset (iUnion₂_subset fun q hqs => ?_) (iUnion₂_subset fun q hqs => ?_)
    · have hqK : q ∈ K_sym := hs_mid_sub' q hqs
      simp only [rad_mid, hqK, dite_true]
      exact (Metric.closedBall_subset_closedBall (half_le_self (hBall_mid q hqK).choose_spec.1.le)).trans
        (hBall_mid q hqK).choose_spec.2.1
    · have hqK : q ∈ K_sym := hs_mid_sub' q hqs
      simp only [rad_mid, hqK, dite_true]
      exact (Metric.closedBall_subset_closedBall (half_le_self (hBall_mid q hqK).choose_spec.1.le)).trans
        (hBall_mid q hqK).choose_spec.2.2
  let r_half : ℝ := r_G / 2
  have hr_half : 0 < r_half := half_pos hr_G
  have hBox_sub : C_mid ×ˢ Metric.closedBall (0 : Point) r_half ⊆ Ω₁ ×ˢ Metric.ball (0 : Point) r_G :=
    fun q hq => ⟨(hC_mid_in hq.1).1, Metric.closedBall_subset_ball (by dsimp [r_half]; linarith) hq.2⟩
  have hBox_comp : IsCompact (C_mid ×ˢ Metric.closedBall (0 : Point) r_half) :=
    hC_mid_comp.prod (isCompact_closedBall (0 : Point) r_half)
  have hBG_ex : ∃ B_G : ℝ, 0 < B_G ∧
      ∀ q ∈ Ω_mid ×ˢ Metric.ball (0 : Point) r_half,
        ∀ i j : Index, ‖G q i j‖ ≤ B_G ∧ ‖(G q)⁻¹ i j‖ ≤ B_G := by
    have hbd1 : ∀ i j : Index, ∃ M : ℝ, ∀ q ∈ C_mid ×ˢ Metric.closedBall (0 : Point) r_half, ‖G q i j‖ ≤ M :=
      fun i j => hBox_comp.exists_bound_of_continuousOn
        (fun q hq => (hG_an i j q (hBox_sub hq)).continuousAt.continuousWithinAt)
    have hbd2 : ∀ i j : Index, ∃ M : ℝ, ∀ q ∈ C_mid ×ˢ Metric.closedBall (0 : Point) r_half, ‖(G q)⁻¹ i j‖ ≤ M :=
      fun i j => hBox_comp.exists_bound_of_continuousOn fun q hq =>
        (s31a_analyticAt_inv (fun a' b' => hG_an a' b' q (hBox_sub hq))
          (hG_det q (hBox_sub hq)).1 i j).continuousAt.continuousWithinAt
    let B_G : ℝ := 1 + ∑ i : Index, ∑ j : Index,
      (max 0 (hbd1 i j).choose + max 0 (hbd2 i j).choose)
    have hBG_pos : 0 < B_G := by
      have : 0 ≤ ∑ i : Index, ∑ j : Index, (max 0 (hbd1 i j).choose + max 0 (hbd2 i j).choose) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (le_max_left _ _) (le_max_left _ _)
      linarith
    refine ⟨B_G, hBG_pos, fun q hq i j => ?_⟩
    have hqC : q ∈ C_mid ×ˢ Metric.closedBall (0 : Point) r_half :=
      ⟨hcl_mid_sub (subset_closure hq.1), Metric.ball_subset_closedBall hq.2⟩
    have hle : max 0 (hbd1 i j).choose + max 0 (hbd2 i j).choose ≤
        ∑ a' : Index, ∑ b' : Index, (max 0 (hbd1 a' b').choose + max 0 (hbd2 a' b').choose) := by
      have h1 : max 0 (hbd1 i j).choose + max 0 (hbd2 i j).choose ≤
          ∑ b' : Index, (max 0 (hbd1 i b').choose + max 0 (hbd2 i b').choose) :=
        Finset.single_le_sum (f := fun b' : Index => max 0 (hbd1 i b').choose + max 0 (hbd2 i b').choose)
          (fun b' _ => add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ j)
      have h2 : ∑ b' : Index, (max 0 (hbd1 i b').choose + max 0 (hbd2 i b').choose) ≤
          ∑ a' : Index, ∑ b' : Index, (max 0 (hbd1 a' b').choose + max 0 (hbd2 a' b').choose) :=
        Finset.single_le_sum
          (f := fun a' : Index => ∑ b' : Index, (max 0 (hbd1 a' b').choose + max 0 (hbd2 a' b').choose))
          (fun a' _ => Finset.sum_nonneg fun b' _ => add_nonneg (le_max_left _ _) (le_max_left _ _))
          (Finset.mem_univ i)
      exact h1.trans h2
    have h1 := (hbd1 i j).choose_spec q hqC
    have h2 := (hbd2 i j).choose_spec q hqC
    have hBdef : B_G = 1 + ∑ a' : Index, ∑ b' : Index,
        (max 0 (hbd1 a' b').choose + max 0 (hbd2 a' b').choose) := rfl
    constructor <;>
      linarith [hBdef, hle, h1, h2,
        le_max_left (0 : ℝ) (hbd1 i j).choose, le_max_right (0 : ℝ) (hbd1 i j).choose,
        le_max_left (0 : ℝ) (hbd2 i j).choose, le_max_right (0 : ℝ) (hbd2 i j).choose]
  obtain ⟨B_G, _, hBG⟩ := hBG_ex
  obtain ⟨ρ₁, K₁, hρ₁_pos, _, hExp⟩ := hExpJ r_half B_G hr_half
  obtain ⟨φ_exp, hφ_an, hgN_an, hφ_spec⟩ := hExp (H1PassiveParameterV1 k) Ω_mid G hΩ_mid_open
    (fun i j => (hG_an i j).mono fun q hq =>
      ⟨(hC_mid_in (hcl_mid_sub (subset_closure hq.1))).1,
       Metric.ball_subset_ball (by dsimp [r_half]; linarith) hq.2⟩)
    (fun q hq =>
      let hq1 : q ∈ Ω₁ ×ˢ Metric.ball (0 : Point) r_G :=
        ⟨(hC_mid_in (hcl_mid_sub (subset_closure hq.1))).1,
         Metric.ball_subset_ball (by dsimp [r_half]; linarith) hq.2⟩
      ⟨(hG_det q hq1).2, (hG_det q hq1).1, hBG q hq⟩)
  let gN : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ :=
    fun q => ActualNonlinearMetricPullback.pullback (fun z => φ_exp (q.1, z)) (fun z => G (q.1, z)) q.2
  have hB_N_pos : 0 < max 1 K₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 K₁)
  have hgN_normal : ∀ p ∈ Ω_mid,
      gN (p, 0) = FixedTangent.metric ∧
      IsMarkedNormalEinsteinOn (L p.1 p.2) (fun x => gN (p, x)) ρ₁ ∧
      IsMarkedEinsteinGerm (L p.1 p.2) (fun x => gN (p, x)) ∧
      IsFixedMarkIsometryVia (fun x => φ_exp (p, x)) (fun x => gN (p, x)) (fun x => G (p, x)) := by
    intro p hp
    have hp1 : p ∈ Ω₁ := (hC_mid_in (hcl_mid_sub (subset_closure hp))).1
    have hsp := hφ_spec p hp
    have hGrec := hG_rec p hp1
    have hD_refl : HasFDerivAt (fun z => φ_exp (p, z))
        (LinearEquiv.refl ℂ Point).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
      convert hsp.2.1 using 1
      ext v; simp
    have hGram : (ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point)).transpose *
        G (p, 0) * ActualMarkedMetricTaylor.frameMatrix (LinearEquiv.refl ℂ Point) = FixedTangent.metric := by
      rw [OriginalHorizontalNormalCoordinates.identity_frameMatrix, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one, hGrec.1]
    have hgN0 : gN (p, 0) = FixedTangent.metric :=
      ActualNonlinearMetricPullback.pullback_origin _ _ 0 (LinearEquiv.refl ℂ Point)
        hsp.1 hD_refl hGram
    have hG_ein_all : ∀ y ∈ Metric.ball (0 : Point) r_half, ∀ b c,
        WaveMetricGeometry.ricci (fun z => G (p, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => G (p, z))) y b c =
          L p.1 p.2 * G (p, y) b c := by
      intro y hy b c
      have hAnL : AnalyticOnNhd ℂ (fun z => WaveMetricGeometry.ricci (fun u => G (p, u))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun u => G (p, u))) z b c)
          (Metric.ball 0 r_half) := fun z hz =>
        have hzG : (p, z) ∈ Ω₁ ×ˢ Metric.ball (0 : Point) r_G :=
          ⟨hp1, Metric.ball_subset_ball (by dsimp [r_half]; linarith) hz⟩
        s31a_analyticAt_ricci
          (fun i j => (hG_an i j (p, z) hzG).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
          (hG_det (p, z) hzG).1 b c
      have hAnR : AnalyticOnNhd ℂ (fun z => L p.1 p.2 * G (p, z) b c) (Metric.ball 0 r_half) :=
        fun z hz => analyticAt_const.fun_mul
          ((hG_an b c (p, z) ⟨hp1, Metric.ball_subset_ball (by dsimp [r_half]; linarith) hz⟩).comp_of_eq
            (analyticAt_const.prod analyticAt_id) rfl)
      have hev : (fun z => WaveMetricGeometry.ricci (fun u => G (p, u))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun u => G (p, u))) z b c) =ᶠ[𝓝 (0 : Point)]
          (fun z => L p.1 p.2 * G (p, z) b c) := by
        filter_upwards [hGrec.2.2.1.2.2.2] with z hz; exact hz b c
      exact hAnL.eqOn_of_preconnected_of_eventuallyEq hAnR (convex_ball 0 r_half).isPreconnected
        (Metric.mem_ball_self hr_half) hev hy
    have hNorm : IsMarkedNormalEinsteinOn (L p.1 p.2) (fun x => gN (p, x)) ρ₁ := by
      refine ⟨hρ₁_pos, hgN0, fun x hx => ?_⟩
      have hxs := hsp.2.2 x hx
      have hφxG : (p, φ_exp (p, x)) ∈ Ω₁ ×ˢ Metric.ball (0 : Point) r_G :=
        ⟨hp1, Metric.ball_subset_ball (by dsimp [r_half]; linarith) hxs.2.1⟩
      have hgN_an_x : ∀ i j, AnalyticAt ℂ (fun z => gN (p, z) i j) x := fun i j =>
        (hgN_an i j (p, x) ⟨hp, hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hgN_sym_x : ∀ i j, gN (p, x) i j = gN (p, x) j i :=
        ActualNonlinearMetricPullback.pullback_symmetric_at _ _ x (hG_det (p, φ_exp (p, x)) hφxG).2
      have hG_an_φx : ∀ i j, AnalyticAt ℂ (fun z => G (p, z) i j) (φ_exp (p, x)) := fun i j =>
        (hG_an i j (p, φ_exp (p, x)) hφxG).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hG_sym_φx : ∀ᶠ z in 𝓝 (φ_exp (p, x)), ∀ i j, G (p, z) i j = G (p, z) j i := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxs.2.1] with z hz
        exact (hG_det (p, z) ⟨hp1, Metric.ball_subset_ball (by dsimp [r_half]; linarith) hz⟩).2
      have hEin_x : ∀ b c, WaveMetricGeometry.ricci (fun z => gN (p, z))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => gN (p, z))) x b c =
          L p.1 p.2 * gN (p, x) b c := fun b c =>
        ActualRicciCoordinateNaturality.einstein_pullback (fun z => φ_exp (p, z)) (fun z => G (p, z)) x
          hxs.1 hG_an_φx hG_sym_φx hxs.2.2.1 (L p.1 p.2) (hG_ein_all (φ_exp (p, x)) hxs.2.1) b c
      exact ⟨hgN_an_x, hxs.2.2.1, hgN_sym_x, hEin_x, hxs.2.2.2.2⟩
    have hEinG : IsMarkedEinsteinGerm (L p.1 p.2) (fun x => gN (p, x)) := by
      have hmem := Metric.ball_mem_nhds (0 : Point) hρ₁_pos
      refine ⟨(hNorm.2.2 0 (Metric.mem_ball_self hρ₁_pos)).1,
        Filter.eventually_of_mem hmem fun x hx => (hNorm.2.2 x hx).2.2.1, hgN0,
        Filter.eventually_of_mem hmem fun x hx => (hNorm.2.2 x hx).2.2.2.1⟩
    exact ⟨hgN0, hNorm, hEinG, ⟨(hsp.2.2 0 (Metric.mem_ball_self hρ₁_pos)).1, hsp.1, hsp.2.1, EventuallyEq.rfl⟩⟩
  have hgN_sigma : ∀ p ∈ Ω_mid, ∀ x ∈ Metric.ball (0 : Point) ρ₁,
      gN (h4ConjParamV1 p, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN (p, x)) := by
    intro p hp
    have hpbar : h4ConjParamV1 p ∈ Ω_mid := hΩ_mid_sym p hp
    have hp0 : p ∈ Ω₀ := (hC_mid_in (hcl_mid_sub (subset_closure hp))).2
    have hp1 : p ∈ Ω₁ := (hC_mid_in (hcl_mid_sub (subset_closure hp))).1
    have hpbar1 : h4ConjParamV1 p ∈ Ω₁ := (hC_mid_in (hcl_mid_sub (subset_closure hpbar))).1
    have hN := (hgN_normal p hp).2.1
    have hNbar := (hgN_normal (h4ConjParamV1 p) hpbar).2.1
    have hEin := (hgN_normal p hp).2.2.1
    have hEinBar := (hgN_normal (h4ConjParamV1 p) hpbar).2.2.1
    have hPair_p := hPairRec p hp0
    have hΛ_eq : star (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) = L p.1 p.2 := by
      rw [hPair_p.1, star_star]
    have hNconj : IsMarkedNormalEinsteinOn (L p.1 p.2) (conjMetric (fun x => gN (h4ConjParamV1 p, x))) ρ₁ := by
      have h := h84c.2.2.2.2.2.2.2.1 (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) _ ρ₁ hNbar
      rwa [hΛ_eq] at h
    have hRec_p := hRecInv (L p.1 p.2) (fun x => gN (p, x)) (fun x => G (p, x))
      hEin (hG_rec p hp1).2.2.1 ⟨_, (hgN_normal p hp).2.2.2⟩
    have hRec_pb := hRecInv (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)
      (fun x => gN (h4ConjParamV1 p, x)) (fun x => G (h4ConjParamV1 p, x))
      hEinBar (hG_rec (h4ConjParamV1 p) hpbar1).2.2.1 ⟨_, (hgN_normal (h4ConjParamV1 p) hpbar).2.2.2⟩
    have hGrecPair := hPair_p.2 (fun x => G (p, x)) (fun x => G (h4ConjParamV1 p, x))
      (hG_rec p hp1).2.1 (hG_rec (h4ConjParamV1 p) hpbar1).2.1
    have hdbar0 : (gN (h4ConjParamV1 p, 0)).det ≠ 0 :=
      (hNbar.2.2 0 (Metric.mem_ball_self hρ₁_pos)).2.1
    have hRec_eq : ∀ r : ℕ,
        germRecordPair (L p.1 p.2) (conjMetric (fun x => gN (h4ConjParamV1 p, x))) r =
          germRecordPair (L p.1 p.2) (fun x => gN (p, x)) r := fun r => by
      have hc := h84c.2.2.2.2.2.2.2.2.2.1 (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)
        (fun x => gN (h4ConjParamV1 p, x)) hEinBar.1 hdbar0 r
      rw [hΛ_eq] at hc
      apply Prod.ext
      · change germPlusRecord (L p.1 p.2) (conjMetric (fun x => gN (h4ConjParamV1 p, x))) r =
          germPlusRecord (L p.1 p.2) (fun x => gN (p, x)) r
        rw [hc.1, hRec_pb.2, (hGrecPair r).2, h84c.2.2.2.1, ← hRec_p.1]
      · change germMinusRecord (L p.1 p.2) (conjMetric (fun x => gN (h4ConjParamV1 p, x))) r =
          germMinusRecord (L p.1 p.2) (fun x => gN (p, x)) r
        rw [hc.2, hRec_pb.1, (hGrecPair r).1, h84c.2.2.1, ← hRec_p.2]
    have hmem := Metric.ball_mem_nhds (0 : Point) hρ₁_pos
    have hGerm : conjMetric (fun x => gN (h4ConjParamV1 p, x)) =ᶠ[𝓝 (0 : Point)] fun x => gN (p, x) :=
      hA4.2.2 (conjMetric (fun x => gN (h4ConjParamV1 p, x))) (fun x => gN (p, x)) (L p.1 p.2)
        (hNconj.2.2 0 (Metric.mem_ball_self hρ₁_pos)).1 (hN.2.2 0 (Metric.mem_ball_self hρ₁_pos)).1
        (Filter.eventually_of_mem hmem fun x hx => (hNconj.2.2 x hx).2.2.1)
        (Filter.eventually_of_mem hmem fun x hx => (hN.2.2 x hx).2.2.1)
        hNconj.2.1 hN.2.1
        (Filter.eventually_of_mem hmem fun x hx => (hNconj.2.2 x hx).2.2.2.1)
        (Filter.eventually_of_mem hmem fun x hx => (hN.2.2 x hx).2.2.2.1)
        (Filter.eventually_of_mem hmem fun x hx => (hNconj.2.2 x hx).2.2.2.2)
        (Filter.eventually_of_mem hmem fun x hx => (hN.2.2 x hx).2.2.2.2)
        hRec_eq
    intro x hx
    have hEqAll : conjMetric (fun z => gN (h4ConjParamV1 p, z)) x = gN (p, x) := by
      ext i j
      have h1 : AnalyticOnNhd ℂ (fun z => conjMetric (fun u => gN (h4ConjParamV1 p, u)) z i j)
          (Metric.ball 0 ρ₁) := fun z hz => (hNconj.2.2 z hz).1 i j
      have h2 : AnalyticOnNhd ℂ (fun z => gN (p, z) i j) (Metric.ball 0 ρ₁) :=
        fun z hz => (hN.2.2 z hz).1 i j
      exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_ball 0 ρ₁).isPreconnected
        (Metric.mem_ball_self hρ₁_pos) (hGerm.mono fun z hz => congrFun (congrFun hz i) j) hx
    have hsig := congrArg LorentzWavePair.sigmaMatrix hEqAll
    simpa only [conjMetric, LorentzWavePair.sigmaMatrix_sigmaMatrix] using hsig
  obtain ⟨Ω_cov, ρ_N, ψ_exp, hΩ_cov_open, hK_Ω_cov, hΩ_cov_mid, hΩ_cov_comp, hΩ_cov_sym,
      hρ_N_pos, hρ_N_le_ρ₁, hψ_an, hψ_spec⟩ :=
    s31a_glue_exp_inv hK_comp hK_sym hΩ_mid_open hK_Ω_mid hC_mid_comp hcl_mid_sub hρ₁_pos hφ_an
      (fun p hp => ⟨(hφ_spec p hp).1, (hφ_spec p hp).2.1,
        ((hφ_spec p hp).2.2 0 (Metric.mem_ball_self hρ₁_pos)).1⟩)
  refine ⟨P_open, f₁, Ω_cov, r_G, ρ_N, max 1 K₁, G, gN, φ_exp, ψ_exp,
    hP_open, hP_core, hP_sky, hRel,
    (fun q hq => hU_sub ⟨(hC_mid_in (hcl_mid_sub (subset_closure (hΩ_cov_mid hq.1)))).1, hq.2⟩),
    hS₁_open, hCoreS₁, hf₁, hf₁_match,
    hΩ_cov_open, hK_Ω_cov, fun p hp => (hC_mid_in (hcl_mid_sub (subset_closure (hΩ_cov_mid hp)))).2,
    hΩ_cov_comp, hΩ_cov_sym, hr_G, hρ_N_pos, hB_N_pos,
    hΛ_an.mono fun p hp => (hC_mid_in (hcl_mid_sub (subset_closure (hΩ_cov_mid hp)))).1,
    fun j l => (hG_an j l).mono fun q hq => ⟨(hC_mid_in (hcl_mid_sub (subset_closure (hΩ_cov_mid hq.1)))).1, hq.2⟩,
    fun q hq => hG_det q ⟨(hC_mid_in (hcl_mid_sub (subset_closure (hΩ_cov_mid hq.1)))).1, hq.2⟩,
    fun p hp => hG_rec p (hC_mid_in (hcl_mid_sub (subset_closure (hΩ_cov_mid hp)))).1,
    fun j l => (hgN_an j l).mono fun q hq => ⟨hΩ_cov_mid hq.1, Metric.ball_subset_ball hρ_N_le_ρ₁ hq.2⟩,
    fun q hq => by
      have hqm : q ∈ Ω_mid ×ˢ Metric.ball (0 : Point) ρ₁ :=
        ⟨hΩ_cov_mid hq.1, Metric.ball_subset_ball hρ_N_le_ρ₁ hq.2⟩
      have hsp := (hφ_spec q.1 hqm.1).2.2 q.2 hqm.2
      have hq1 : (q.1, φ_exp q) ∈ Ω₁ ×ˢ Metric.ball (0 : Point) r_G :=
        ⟨(hC_mid_in (hcl_mid_sub (subset_closure hqm.1))).1,
         Metric.ball_subset_ball (by dsimp [r_half]; linarith) hsp.2.1⟩
      exact ⟨ActualNonlinearMetricPullback.pullback_symmetric_at _ _ q.2 (hG_det _ hq1).2,
        hsp.2.2.1, fun j l => ⟨(hsp.2.2.2.1 j l).1.trans (le_max_right 1 K₁),
          (hsp.2.2.2.1 j l).2.trans (le_max_right 1 K₁)⟩⟩,
    hφ_an.mono fun q hq => ⟨hΩ_cov_mid hq.1, Metric.ball_subset_ball hρ_N_le_ρ₁ hq.2⟩,
    hψ_an,
    fun q hq => Metric.ball_subset_ball (by dsimp [r_half]; linarith)
      ((hφ_spec q.1 (hΩ_cov_mid hq.1)).2.2 q.2 (Metric.ball_subset_ball hρ_N_le_ρ₁ hq.2)).2.1,
    fun p hp => ?_⟩
  have hpm : p ∈ Ω_mid := hΩ_cov_mid hp
  have hNorm1 := hgN_normal p hpm
  have hNorm_N : IsMarkedNormalEinsteinOn (L p.1 p.2) (fun x => gN (p, x)) ρ_N :=
    ⟨hρ_N_pos, hNorm1.2.1.2.1, fun x hx => hNorm1.2.1.2.2 x (Metric.ball_subset_ball hρ_N_le_ρ₁ hx)⟩
  obtain ⟨hψ0, hψ_der, hleft, hright⟩ := hψ_spec p hp
  have hψ_an0 : AnalyticAt ℂ (fun y => ψ_exp (p, y)) 0 :=
    (hψ_an (p, 0) ⟨hp, Metric.mem_ball_self hρ_N_pos⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hψ_iso : IsFixedMarkIsometryVia (fun y => ψ_exp (p, y)) (fun x => G (p, x)) (fun x => gN (p, x)) := by
    refine ⟨hψ_an0, hψ0, hψ_der, ?_⟩
    exact (OriginalAnalyticFormalRealization.pullback_comp_germ
      (fun y => ψ_exp (p, y)) (fun x => φ_exp (p, x)) (fun x => G (p, x))
      hψ_an0 hψ0 ((hφ_spec p hpm).2.2 0 (Metric.mem_ball_self hρ₁_pos)).1).symm.trans
      (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id
        (fun y => φ_exp (p, ψ_exp (p, y))) (fun x => G (p, x)) hright)
  exact ⟨hNorm1.1, hNorm_N, hNorm1.2.2.1, (hφ_spec p hpm).1, (hφ_spec p hpm).2.1,
    hψ0, hψ_der, hNorm1.2.2.2, hψ_iso, hleft, hright,
    fun x hx => hgN_sigma p hpm x (Metric.ball_subset_ball hρ_N_le_ρ₁ hx)⟩

/-! ### Section 4: Part 3 & Assembly -/

private lemma s31a_part3
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h57rec : T_5_7_affine_recognition_v1)
    (h84rb : T_8_4_real_bridge) :
    ∀ (Λ : ℂ) {ι κ : Type} (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
      (h₁ h₂ : CalibratedAffineHom ι κ),
      IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
      IsCalibratedAffineComparison C₁ C₂ h₁ → IsCalibratedAffineComparison C₁ C₂ h₂ →
      CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂ := by
  intro Λ ι κ C₁ C₂ h₁ h₂ hC₁ hC₂ hh₁ hh₂
  obtain ⟨g₁, _, _, _, _, _, _, _, _, hRec₁, _, hEin₁, _⟩ := h57.1.2.1 Λ ι C₁ hC₁
  obtain ⟨g₂, _, _, _, _, _, _, _, _, hRec₂, _, hEin₂, _⟩ := h57.1.2.1 Λ κ C₂ hC₂
  have hFF := h57rec.2.2.1 Λ ι κ C₁ C₂ hC₁ hC₂ g₁ g₂ hRec₁ hRec₂
  have hIso₁ : IsFixedMarkIsometryVia h₁.base g₁ g₂ := hFF.1 h₁ hh₁
  have hIso₂ : IsFixedMarkIsometryVia h₂.base g₁ g₂ := hFF.1 h₂ hh₂
  have hBaseEq : h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base :=
    h84rb.2.2.2.2.1 Λ g₁ g₂ h₁.base h₂.base hEin₁ hEin₂ hIso₁ hIso₂
  exact hFF.2.2 h₁ h₂ hh₁ hh₂ hBaseEq

theorem S_h_4c2d_lorentz_family_normal_metric_v1_projective_v1_v1
    (hCone : T_h_4c2c_retained_analytic_cone_flat_v1)
    (hBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (hExpJ : T_4_1_family_exponential_joint)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h57rec : T_5_7_affine_recognition_v1)
    (h84c : T_8_4_conj_holomorphic)
    (h84r : T_8_4_record_reality_equiv)
    (h84rb : T_8_4_real_bridge)
    (h84b : T_8_4_real_complexify_basic)
    (hA4 : T_a_4_formal_marked_normal_uniqueness)
    (hOsg : T_holo_osgood) :
    T_h_4c2d_lorentz_family_normal_metric_v1_projective_v1 :=
  ⟨s31a_part1 hBridge h84r h84b h84c hOsg,
   fun F K_sym Ω₀ hPair => s31a_part2 hCone hBridge hExpJ hRecInv h84c hA4 F K_sym Ω₀ hPair,
   s31a_part3 h57 h57rec h84rb⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
