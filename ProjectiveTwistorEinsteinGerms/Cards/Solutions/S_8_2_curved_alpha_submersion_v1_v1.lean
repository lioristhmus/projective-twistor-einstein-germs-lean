module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_alpha_submersion_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_alpha_submersion_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_canonical
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_incidence_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_normal_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_twist_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_rulings
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_canonical_conj
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_sky_branch_value
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_integrable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_cotangent_contact_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_2_curved_alpha_submersion_v1` (Theorem 8.2 Block CL-C1)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology

/-! ### Part 0: Scalar curvature identity, general helpers, linear ODE uniqueness, and radial frame uniqueness -/

private lemma clc_hasDerivAt_pi {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕂 (E i)]
    {φ : 𝕂 → ∀ i, E i} {φ' : ∀ i, E i} {x : 𝕂} :
    HasDerivAt φ φ' x ↔ ∀ i, HasDerivAt (fun t => φ t i) (φ' i) x :=
  hasFDerivAtFilter_pi'

private lemma clc_hasDerivAt_prodMk {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
    [NormedAddCommGroup F] [NormedSpace 𝕂 F]
    {f : 𝕂 → E} {g : 𝕂 → F} {f' : E} {g' : F} {x : 𝕂}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => (f t, g t)) (f', g') x := by
  have h1 := hf.prodMk hg
  have h2 : (ContinuousLinearMap.toSpanSingleton 𝕂 f').prod
      (ContinuousLinearMap.toSpanSingleton 𝕂 g') =
      ContinuousLinearMap.toSpanSingleton 𝕂 (f', g') :=
    ContinuousLinearMap.ext fun c => Prod.ext
      (by simp [ContinuousLinearMap.toSpanSingleton_apply])
      (by simp [ContinuousLinearMap.toSpanSingleton_apply])
  rw [h2] at h1
  exact h1

private lemma clc_p1Normal_norm_le_one (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h1
  · exact h1
  · push Not at h1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h1.le

private lemma clc_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  have hd := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

private lemma clc_metricPair_orth (H E : Matrix Index Index ℂ)
    (hOrth : E.transpose * H * E = FixedTangent.metric) (u v : Point) :
    metricPair H (E.mulVec u) (E.mulVec v) = metricPair FixedTangent.metric u v := by
  unfold metricPair
  calc dotProduct (E.mulVec u) (H.mulVec (E.mulVec v))
      = dotProduct (H.mulVec (E.mulVec v)) (E.mulVec u) := dotProduct_comm _ _
    _ = dotProduct (Matrix.vecMul (H.mulVec (E.mulVec v)) E) u := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (E.transpose.mulVec (H.mulVec (E.mulVec v))) u := by rw [Matrix.mulVec_transpose]
    _ = dotProduct u ((E.transpose * H * E).mulVec v) := by
        rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct u (FixedTangent.metric.mulVec v) := by rw [hOrth]

private lemma clc_firstNonzeroFin3_ne_zero {ξ : Fin 3 → ℂ} (hξ : ξ ≠ 0) :
    ξ (firstNonzeroFin3 ξ) ≠ 0 := by
  unfold firstNonzeroFin3
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · intro h2
    apply hξ
    ext m
    fin_cases m
    · exact not_ne_iff.mp h0
    · exact not_ne_iff.mp h1
    · exact h2

private lemma clc_cotCovector_normalized (l : Fin 3) (ξ : Fin 3 → ℂ) (hl : ξ l ≠ 0) :
    cotCovector l ![ξ (cotIdx1 l) / ξ l, ξ (cotIdx2 l) / ξ l] = (ξ l)⁻¹ • ξ := by
  ext m
  fin_cases l <;> fin_cases m <;>
    simp only [cotCovector, cotIdx1, cotIdx2, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;>
    first | exact (inv_mul_cancel₀ (by simpa using hl)).symm | exact div_eq_inv_mul _ _

private lemma clc_mem_O_self {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {i : ι} {x : Fin n → ℂ} (hx : x ∈ U i) : x ∈ O i i := by
  rw [(hA.2.2.1 i).1]; exact hx

private lemma clc_atlasInChart_self {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {i : ι} {x : Fin n → ℂ} (hx : x ∈ U i) :
    AtlasInChart O (i, x) i :=
  clc_mem_O_self hA hx

private lemma clc_markScalarCurvature_of_einstein (Λ : ℂ) (g : MetricField)
    (hg0 : g 0 = FixedTangent.metric)
    (hRic0 : ∀ b c, WaveMetricGeometry.ricci g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) 0 b c = Λ * g 0 b c) :
    markScalarCurvature g / 4 = Λ := by
  have hInv0 : ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g 0 = FixedTangent.metric := by
    change (g 0)⁻¹ = FixedTangent.metric
    rw [hg0]
    have hmul : FixedTangent.metric * FixedTangent.metric = 1 := FixedTangent.metric_mul_self
    exact Matrix.inv_eq_right_inv hmul
  have hVal : markScalarCurvature g = 4 * Λ := by
    unfold markScalarCurvature
    simp_rw [hInv0, hRic0, hg0]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower]
    norm_num
    ring
  rw [hVal]
  ring

/-! ### Part 1: Canonical ray tuple satisfies `IsRayObjectT` and `RayRecoversT` -/

private lemma clc_isMarkedEinsteinGerm_of_normal (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (hNorm : IsMarkedNormalEinsteinOn Λ h ρ) : IsMarkedEinsteinGerm Λ h := by
  have hBall : ball (0 : Point) ρ ∈ 𝓝 (0 : Point) := ball_mem_nhds 0 hNorm.1
  refine ⟨fun i j => (hNorm.2.2 0 (mem_ball_self hNorm.1)).1 i j,
    Filter.mem_of_superset hBall (fun x hx => (hNorm.2.2 x hx).2.2.1),
    hNorm.2.1,
    Filter.mem_of_superset hBall (fun x hx => (hNorm.2.2 x hx).2.2.2.1)⟩

private lemma clc_canonical_ray_object
    (hRayCan : T_4_2_ray_canonical)
    (hSkyInc : T_4_2_sky_incidence_core)
    (hTrBun : T_4_2_tractor_bundle_core)
    (hTrNorm : T_4_2_tractor_normal_core)
    (hRayFrame : T_4_2_ray_frame_core)
    (hTwist : T_4_2_ray_twist_section)
    (hRulings : T_4_2_ray_rulings)
    (Λ : ℂ) (h : MetricField) (hGerm : IsMarkedEinsteinGerm Λ h) :
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T : ℝ),
      let e := Equiv.refl (Bool × Bool)
      let S_can := canonicalRayTuple Λ h F γ P R T
      IsHitFlowData h F γ ρ₀ R K T ∧
      IsTractorTransportOn Λ h R K T γ P ∧
      IsHitTransition F γ T R e (hitTransition F γ T R e) ∧
      IsRayObjectT Λ S_can ∧
      RayRecoversT S_can h ∧
      IsCanonicalRayOf Λ h S_can := by
  obtain ⟨F, γ, P, ρ₀, R, K, T, hHit, hTr, hAll⟩ := hRayCan Λ h hGerm
  let e := Equiv.refl (Bool × Bool)
  obtain ⟨hTrans, hCan⟩ := hAll (Bool × Bool) e
  have hRpos : 0 < R := hHit.1
  have h3RT : 3 * R ≤ T := hHit.2.1
  have hInc := hSkyInc h F γ ρ₀ R K T R T (Bool × Bool) e (hitTransition F γ T R e)
    hHit hRpos le_rfl h3RT le_rfl hTrans
  have hBun := hTrBun Λ h F γ P ρ₀ R K T R T (Bool × Bool) e (hitTransition F γ T R e)
    hHit hTr hRpos le_rfl h3RT le_rfl hTrans
  have hNormEv := hTrNorm Λ h hGerm
  have hFrameBall : ∀ x : MPt, ‖x‖ < R / 5 →
      IsRayFrameAt (fun i j => hitOverlap F γ T R (e i) (e j)) (hitTransition F γ T R e)
        (skyFamily F γ T R e) (tractorTransition F γ P T e (hitTransition F γ T R e))
        tractorChartForm (tractorI Λ) tractorY (tractorT e)
        (skyFrame F γ P T R e (hitTransition F γ T R e)) (trConnCLM Λ h)
        (fun _ => trI Λ) (fun _ => trX) (fun y => trFormMatAt (h y)) x :=
    hRayFrame Λ h F γ P ρ₀ R K T R T (Bool × Bool) e (hitTransition F γ T R e)
      hHit hTr hRpos le_rfl h3RT le_rfl hTrans
  have hTwistBall := hTwist Λ h F γ P ρ₀ R K T R T (Bool × Bool) e (hitTransition F γ T R e)
    hHit hTr hRpos le_rfl h3RT le_rfl hTrans
  have hRul := hRulings h F γ ρ₀ R K T R T (Bool × Bool) e (hitTransition F γ T R e)
    hHit hRpos le_rfl h3RT le_rfl hTrans hGerm.2.2.1
  have hR5 : 0 < R / 5 := by linarith
  have hBall5 : ball (0 : MPt) (R / 5) ∈ 𝓝 (0 : MPt) := ball_mem_nhds 0 hR5
  have hFrame0 := hFrameBall 0 (by simpa using hR5)
  have hRayObj : IsRayObjectT Λ (canonicalRayTuple Λ h F γ P R T) := by
    refine ⟨⟨hInc, hBun.1, hBun.2.1, hBun.2.2.1, hBun.2.2.2.1,
        fun i w _ => (hBun.2.2.2.2.2.1 i w).1,
        fun i w _ => (hBun.2.2.2.2.2.1 i w).2,
        ⟨skyFrame F γ P T R e (hitTransition F γ T R e) 0, hFrame0.1,
          fun a b z i hi => (hFrame0.2.2.2 a b z i hi).1⟩, ?_⟩, ?_, hRul.1, hRul.2⟩
    · filter_upwards [hBall5] with x hx
      have ht := hTwistBall x (mem_ball_zero_iff.mp hx)
      exact ⟨skyTransl F γ T R e (hitTransition F γ T R e) x, ht.1, ht.2.1, ht.2.2⟩
    · refine ⟨skyFrame F γ P T R e (hitTransition F γ T R e), trConnCLM Λ h,
        fun _ => trI Λ, fun _ => trX, fun y => trFormMatAt (h y), ?_, ?_⟩
      · filter_upwards [hBall5, hNormEv] with x hx hxN
        exact ⟨hFrameBall x (mem_ball_zero_iff.mp hx), hxN.1⟩
      · rw [hNormEv.self_of_nhds.2, hGerm.2.2.1]
  have hRec : RayRecoversT (canonicalRayTuple Λ h F γ P R T) h := by
    refine ⟨skyFrame F γ P T R e (hitTransition F γ T R e), trConnCLM Λ h,
      fun _ => trI Λ, fun _ => trX, fun y => trFormMatAt (h y), ?_, ?_⟩
    · filter_upwards [hBall5] with x hx
      exact hFrameBall x (mem_ball_zero_iff.mp hx)
    · filter_upwards [hNormEv] with x hxN
      exact hxN.2.symm
  exact ⟨F, γ, P, ρ₀, R, K, T, hHit, hTr, hTrans, hRayObj, hRec, hCan⟩

/-! ### Part 2: Spinor-algebra identities and `alphaField` / `alphaFieldNorm` -/

private lemma clc_p1Spinor_eq_alphaPiUp (b : Bool) (ζ : ℂ) (A' : SpinIndex) :
    p1Spinor b ζ A' = (if b then (1 : ℂ) else -1) * alphaPiUp (!b) (-ζ) A' := by
  cases b <;> fin_cases A' <;>
    simp [p1Spinor, p1Hat, alphaPiUp, alphaPiLow, FixedTangent.epsilonUpper,
      FixedTangent.epsilonLower, Fin.sum_univ_two]

private lemma clc_alphaPiLow_swap (a : Bool) {ζ : ℂ} (hζ : ζ ≠ 0) (A' : SpinIndex) :
    alphaPiLow (!a) ζ⁻¹ A' = ζ⁻¹ * alphaPiLow a ζ A' := by
  cases a <;> fin_cases A' <;> simp [alphaPiLow] <;> field_simp

private lemma clc_p1Normal_neg_not (b : Bool) (ζ : ℂ) :
    p1Normal (!b) (-ζ) = (!(p1Normal b ζ).1, -(p1Normal b ζ).2) := by
  unfold p1Normal
  rw [norm_neg]
  split_ifs
  · simp
  · simp [Bool.not_not, inv_neg]

private lemma clc_p1Same_neg_not {a a' : Bool} {z z' : ℂ} :
    P1Same (!a) (-z) (!a') (-z') ↔ P1Same a z a' z' := by
  unfold P1Same
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨by cases a <;> cases a' <;> simp at h1 ⊢, neg_inj.mp h2⟩
    · refine Or.inr ⟨fun he => h1 (congrArg (!·) he), neg_ne_zero.mp h2, ?_⟩
      have : -z' = -(z⁻¹) := by rwa [inv_neg] at h3
      exact neg_inj.mp this
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨congrArg (!·) h1, congrArg Neg.neg h2⟩
    · refine Or.inr ⟨fun he => h1 (by cases a <;> cases a' <;> simp at he ⊢), neg_ne_zero.mpr h2, ?_⟩
      rw [h3, inv_neg]

private lemma clc_metricPair_tensor_alpha_null (lam : SpinIndex → ℂ) (a : Bool) (ζ : ℂ) (A : SpinIndex) :
    metricPair FixedTangent.metric (fun idx => lam idx.1 * alphaPiUp a ζ idx.2)
      (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0) = 0 := by
  unfold metricPair Matrix.mulVec dotProduct
  cases a <;> fin_cases A <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower,
      FixedTangent.epsilonUpper, alphaPiUp, alphaPiLow]

private lemma clc_toLp_norm_le_two_mul (x : Point) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ≤ 2 * ‖x‖ := by
  have hSq : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Index, ‖x i‖ ^ 2
        ≤ ∑ _i : Index, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
      _ = (2 * ‖x‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          norm_num; ring
  have h1 : 0 ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * ‖x‖ := by positivity
  nlinarith

private lemma clc_hitBase_linear (c : Bool × Bool) :
    ∃ L : (Fin 5 → ℂ) →L[ℂ] Point, (∀ w, L w = hitBase c w) ∧
      ∀ v : Point, v (p1Hat c.1, p1Hat c.2) = 0 → ∃ δ : Fin 5 → ℂ,
        hitBase c δ = v ∧ δ 3 = 0 ∧ δ 4 = 0 := by
  let L : (Fin 5 → ℂ) →L[ℂ] Point :=
    ContinuousLinearMap.pi fun p => hitCoordCLM c p
  have hL : ∀ w, L w = hitBase c w := by
    intro w; ext p
    simp only [L, ContinuousLinearMap.pi_apply, hitCoordCLM, hitBase]
    split_ifs <;> rfl
  refine ⟨L, hL, fun v hv => ?_⟩
  let δ : Fin 5 → ℂ := ![v (p1Other c.1, p1Hat c.2), v (p1Hat c.1, p1Other c.2),
    v (p1Other c.1, p1Other c.2), 0, 0]
  refine ⟨δ, ?_, rfl, rfl⟩
  ext ⟨A, A'⟩
  rcases c with ⟨c₁, c₂⟩
  cases c₁ <;> cases c₂ <;> fin_cases A <;> fin_cases A' <;>
    simp [hitBase, p1Hat, p1Other, δ] at hv ⊢ <;>
    exact hv.symm

/-! ### Part 5: Curved conormal sky properties, `CPlus` on skies, and central-sky injectivity -/

private lemma clc_conormalFrame_dot_fderiv_H
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    (x : Point) (a : Bool) (ζ : ℂ) (A : SpinIndex)
    (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r) (hζ : ‖ζ‖ < 4 / 3)
    (_hx_ball : x ∈ ball (0 : Point) R₀) (hE_det : (E x).det ≠ 0)
    (_hDetFree : (alphaFreeMinor E a (x, ζ)).det ≠ 0)
    (W : Point × ℂ) :
    (∑ m : Fin 3, curvedConormalFrameVec E H Γ x a ζ A m * fderiv ℂ (H a) (x, ζ) W m) =
      metricPair FixedTangent.metric (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0)
        ((E x)⁻¹.mulVec W.1) := by
  rcases hQuot.2.2.2.2.2.2.1 with ⟨rH, hrH_gt, _, hH_props⟩
  have hzU : H a (x, ζ) ∈ U3 a := (hQuot.2.2.2.2.2.2.2.2.2.2.1 x a ζ hx hζ).1
  have hlamB : alphaFree a x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith [hQuot.1])]
    intro B
    have hle : ‖alphaFree a x B‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
      cases ha : a <;> simp only [alphaFree, alphaU, alphaV, Bool.false_eq_true, ↓reduceIte]
      · exact (PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) (B, 1))
      · exact (PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) (B, 0))
    linarith [hQuot.1]
  -- Decompose W = dΓ(alphaFree x)(dH W) + vertical in ker(dH) = span{alphaFieldNorm}
  let u : Fin 3 → ℂ := fderiv ℂ (H a) (x, ζ) W
  let W_horiz : Point × ℂ := fderiv ℂ (fun z => Γ a (alphaFree a x) z) (H a (x, ζ)) u
  have hΓDiff : DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
      (alphaFree a x, H a (x, ζ)) :=
    ((hQuot.2.2.2.2.2.2.2.1 a).1 (alphaFree a x, H a (x, ζ)) ⟨hlamB, hzU⟩).differentiableAt
  have hMem : (x, ζ) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 := by
    have hxn : ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro idx; exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) idx
    exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith)⟩
  have hHDiff : DifferentiableAt ℂ (H a) (x, ζ) := ((hH_props a).1 _ hMem).differentiableAt
  let freeCLM : (Point × ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun B =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
        (B, if a then 0 else 1)).comp (ContinuousLinearMap.fst ℂ Point ℂ)
  have hfreeCLM : ∀ q : Point × ℂ, freeCLM q = alphaFree a q.1 := by
    intro q; ext B; cases ha : a <;> simp [freeCLM, alphaFree, alphaU, alphaV, ha]
  have hId : (fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a x, H a (x, ζ))).comp
      (freeCLM.prod (fderiv ℂ (H a) (x, ζ))) = ContinuousLinearMap.id ℂ (Point × ℂ) := by
    have h1 : HasFDerivAt (fun q : Point × ℂ => Γ a (alphaFree a q.1) (H a q))
        ((fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a x, H a (x, ζ))).comp
          (freeCLM.prod (fderiv ℂ (H a) (x, ζ)))) (x, ζ) := by
      have hf : HasFDerivAt (fun q : Point × ℂ => alphaFree a q.1) freeCLM (x, ζ) :=
        freeCLM.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => (hfreeCLM q).symm)
      exact hΓDiff.hasFDerivAt.comp (f := fun q : Point × ℂ => (alphaFree a q.1, H a q)) (x, ζ)
        (hf.prodMk hHDiff.hasFDerivAt)
    have hEqEv : (fun q : Point × ℂ => Γ a (alphaFree a q.1) (H a q)) =ᶠ[𝓝 (x, ζ)] id := by
      have hO1 : IsOpen {q : Point × ℂ | ‖(WithLp.toLp 2 q.1 : EuclideanSpace ℂ Index)‖ < r} :=
        isOpen_lt ((WithLp.linearEquiv 2 ℂ (Index → ℂ)).symm.toContinuousLinearEquiv.continuous.comp
          continuous_fst).norm continuous_const
      have hO2 : IsOpen {q : Point × ℂ | q.2 ∈ ball (0 : ℂ) 2} :=
        isOpen_ball.preimage continuous_snd
      filter_upwards [(hO1.inter hO2).mem_nhds ⟨hx, mem_ball_zero_iff.mpr (by linarith)⟩] with q hq
      exact (hH_props a).2.2.2.1 q hq.1 hq.2
    exact (h1.congr_of_eventuallyEq hEqEv.symm).unique (hasFDerivAt_id (x, ζ))
  have hSplit : W = fderiv ℂ (fun mu => Γ a mu (H a (x, ζ))) (alphaFree a x) (alphaFree a W.1) + W_horiz := by
    have h1 := congrArg (fun L : (Point × ℂ) →L[ℂ] (Point × ℂ) => L W) hId.symm
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, hfreeCLM] at h1
    have hPair : (alphaFree a W.1, u) =
        ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Fin 3 → ℂ) (alphaFree a W.1) +
        ContinuousLinearMap.inr ℂ (Fin 2 → ℂ) (Fin 3 → ℂ) u := by ext <;> simp
    rw [hPair, map_add] at h1
    have hL1 : fderiv ℂ (fun mu => Γ a mu (H a (x, ζ))) (alphaFree a x) =
        (fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a x, H a (x, ζ))).comp
          (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) := by
      have hFD : HasFDerivAt (fun mu => Γ a mu (H a (x, ζ)))
          ((fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a x, H a (x, ζ))).comp
            (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))) (alphaFree a x) :=
        hΓDiff.hasFDerivAt.comp (f := fun mu : Fin 2 → ℂ => (mu, H a (x, ζ))) (alphaFree a x)
          ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
      exact hFD.fderiv
    have hL2 : fderiv ℂ (fun z => Γ a (alphaFree a x) z) (H a (x, ζ)) =
        (fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a x, H a (x, ζ))).comp
          (ContinuousLinearMap.inr ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) := by
      have hFD : HasFDerivAt (fun z => Γ a (alphaFree a x) z)
          ((fderiv ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (alphaFree a x, H a (x, ζ))).comp
            (ContinuousLinearMap.inr ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))) (H a (x, ζ)) :=
        hΓDiff.hasFDerivAt.comp (f := fun z : Fin 3 → ℂ => (alphaFree a x, z)) (H a (x, ζ))
          ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
      exact hFD.fderiv
    dsimp only [W_horiz]
    rw [hL1, hL2]
    exact h1
  -- Show vertical part has zero metricPair with e_A ⊗ alphaPiUp a ζ
  have hΓ_mu := ((hQuot.2.2.2.2.2.2.2.1 a).2.2.1 (H a (x, ζ)) hzU (alphaFree a x) hlamB).2.2.2
  have hΓp : Γ a (alphaFree a x) (H a (x, ζ)) = (x, ζ) :=
    (hH_props a).2.2.2.1 (x, ζ) hx (mem_ball_zero_iff.mpr (by linarith))
  have hVertNull : metricPair FixedTangent.metric
      (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0)
      ((E x)⁻¹.mulVec (fderiv ℂ (fun mu => Γ a mu (H a (x, ζ))) (alphaFree a x) (alphaFree a W.1)).1) = 0 := by
    rw [hΓ_mu.fderiv, hΓp]
    have hInvE : (E x)⁻¹ * E x = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE_det)
    have hV1 : (E x)⁻¹.mulVec (alphaFieldNorm h E a 0 (x, ζ)).1 =
        fun idx => ((alphaFreeMinor E a (x, ζ))⁻¹ idx.1 0) * alphaPiUp a ζ idx.2 := by
      simp only [alphaFieldNorm, alphaField, alphaHorizLift, alphaSpaceVec, Fin.sum_univ_two,
        Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hInvE, Matrix.one_mulVec]
      ext ⟨B, B'⟩; fin_cases B <;> simp
    have hV2 : (E x)⁻¹.mulVec (alphaFieldNorm h E a 1 (x, ζ)).1 =
        fun idx => ((alphaFreeMinor E a (x, ζ))⁻¹ idx.1 1) * alphaPiUp a ζ idx.2 := by
      simp only [alphaFieldNorm, alphaField, alphaHorizLift, alphaSpaceVec, Fin.sum_univ_two,
        Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hInvE, Matrix.one_mulVec]
      ext ⟨B, B'⟩; fin_cases B <;> simp
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Prod.fst_add, Prod.smul_fst, Matrix.mulVec_add,
      Matrix.mulVec_smul, hV1, hV2]
    have hLin : ∀ (v0 v1 : Point) (c0 c1 : ℂ),
        metricPair FixedTangent.metric (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0)
          (c0 • v0 + c1 • v1) =
          c0 * metricPair FixedTangent.metric (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0) v0 +
          c1 * metricPair FixedTangent.metric (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0) v1 := by
      intro v0 v1 c0 c1
      simp only [metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    rw [hLin]
    have hSymm : ∀ (lam : SpinIndex → ℂ),
        metricPair FixedTangent.metric (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0)
          (fun idx => lam idx.1 * alphaPiUp a ζ idx.2) = 0 := by
      intro lam
      have h0 := clc_metricPair_tensor_alpha_null lam a ζ A
      have hSym : ∀ u v : Point, metricPair FixedTangent.metric u v = metricPair FixedTangent.metric v u := by
        intro u v
        simp only [metricPair, Matrix.mulVec, dotProduct]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
          rw [FixedTangent.metric_symmetric p q]; ring
      rw [hSym]; exact h0
    rw [hSymm (fun B => (alphaFreeMinor E a (x, ζ))⁻¹ B 0),
      hSymm (fun B => (alphaFreeMinor E a (x, ζ))⁻¹ B 1), mul_zero, mul_zero, add_zero]
  -- Now compare LHS with metricPair on W_horiz.1
  have hFstDiff : fderiv ℂ (fun z => (Γ a (alphaFree a x) z).1) (H a (x, ζ)) u = W_horiz.1 := by
    have hΓz : DifferentiableAt ℂ (fun z => Γ a (alphaFree a x) z) (H a (x, ζ)) :=
      hΓDiff.comp (H a (x, ζ)) ((differentiableAt_const _).prodMk differentiableAt_id)
    have hf := (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt.comp (H a (x, ζ)) hΓz.hasFDerivAt
    exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] Point => L u) hf.fderiv
  have hW1_eq : (E x)⁻¹.mulVec W.1 =
      (E x)⁻¹.mulVec (fderiv ℂ (fun mu => Γ a mu (H a (x, ζ))) (alphaFree a x) (alphaFree a W.1)).1 +
      (E x)⁻¹.mulVec W_horiz.1 := by
    rw [← Matrix.mulVec_add, ← Prod.fst_add, ← hSplit]
  rw [hW1_eq]
  have hAddM : metricPair FixedTangent.metric (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0)
      ((E x)⁻¹.mulVec (fderiv ℂ (fun mu => Γ a mu (H a (x, ζ))) (alphaFree a x) (alphaFree a W.1)).1 +
        (E x)⁻¹.mulVec W_horiz.1) =
      metricPair FixedTangent.metric (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0)
        ((E x)⁻¹.mulVec W_horiz.1) := by
    simp only [metricPair, Matrix.mulVec_add, dotProduct_add]
    rw [show dotProduct _ (FixedTangent.metric.mulVec ((E x)⁻¹.mulVec _)) = 0 from hVertNull, zero_add]
  rw [hAddM, ← hFstDiff]
  have huExp : u = ∑ m : Fin 3, u m • Pi.single m (1 : ℂ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [huExp]
  rw [map_sum]
  simp only [map_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, metricPair, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold curvedConormalFrameVec metricPair
  rw [mul_comm]

private lemma clc_conormalFrame_at_zero
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hE0 : E 0 = 1) (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    (hFreeDet0 : ∀ (a : Bool) (ζ : ℂ), ‖ζ‖ < 4 / 3 → (alphaFreeMinor E a (0, ζ)).det ≠ 0)
    (a : Bool) (ζ : ℂ) (hζ : ‖ζ‖ < 4 / 3) :
    curvedConormalFrameVec E H Γ 0 a ζ 0 = ![0, -1, 0] ∧
    curvedConormalFrameVec E H Γ 0 a ζ 1 = ![1, 0, 0] := by
  have hE0_det : (E 0).det ≠ 0 := by rw [hE0, Matrix.det_one]; exact one_ne_zero
  have hx0_lp : ‖(WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index)‖ < r := by
    simpa using hQuot.1
  have hx0_R₀ : (0 : Point) ∈ ball (0 : Point) R₀ :=
    mem_ball_self (by linarith [hQuot.1, hQuot.2.1])
  have hH0 := (hQuot.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ (mem_ball_zero_iff.mpr (by linarith))).2
  have hDot := fun A W => clc_conormalFrame_dot_fderiv_H h E R₀ r U3 O3 φ3 Ψ H Γ ℓ hQuot
    0 a ζ A hx0_lp hζ hx0_R₀ hE0_det (hFreeDet0 a ζ hζ) W
  -- Test on 3 vectors whose fderiv H a (0, ζ) images are standard basis vectors e₀, e₁, e₂!
  have hEval : ∀ (A : SpinIndex) (dx : Point) (dζ : ℂ),
      curvedConormalFrameVec E H Γ 0 a ζ A 0 * (∑ A', dx (0, A') * alphaPiLow a ζ A') +
      curvedConormalFrameVec E H Γ 0 a ζ A 1 * (∑ A', dx (1, A') * alphaPiLow a ζ A') +
      curvedConormalFrameVec E H Γ 0 a ζ A 2 * dζ =
      metricPair FixedTangent.metric (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0) dx := by
    intro A dx dζ
    have h1 := hDot A (dx, dζ)
    have hInv1 : (1 : Matrix Index Index ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    rw [hH0 dx dζ, hE0, hInv1, Matrix.one_mulVec] at h1
    simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] using h1
  -- Pick A'₀ where alphaPiLow a ζ A'₀ = 1 (A'₀ = if a then 1 else 0)
  let A'₀ : SpinIndex := if a then 1 else 0
  have hPiLow1 : alphaPiLow a ζ A'₀ = 1 := by cases a <;> simp [A'₀, alphaPiLow]
  have hTest : ∀ (A : SpinIndex) (B : SpinIndex),
      curvedConormalFrameVec E H Γ 0 a ζ A B.castSucc =
        metricPair FixedTangent.metric (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0)
          (Pi.single (B, A'₀) (1 : ℂ)) := by
    intro A B
    have h1 := hEval A (Pi.single (B, A'₀) (1 : ℂ)) 0
    have hS0 : ∑ A', (Pi.single (B, A'₀) (1 : ℂ) : Point) (0, A') * alphaPiLow a ζ A' = if B = 0 then 1 else 0 := by
      fin_cases B <;> cases a <;> simp [A'₀, Fin.sum_univ_two, Pi.single_apply, alphaPiLow]
    have hS1 : ∑ A', (Pi.single (B, A'₀) (1 : ℂ) : Point) (1, A') * alphaPiLow a ζ A' = if B = 1 then 1 else 0 := by
      fin_cases B <;> cases a <;> simp [A'₀, Fin.sum_univ_two, Pi.single_apply, alphaPiLow]
    rw [hS0, hS1, mul_zero, add_zero] at h1
    fin_cases B <;> simpa using h1
  have hTest2 : ∀ A : SpinIndex, curvedConormalFrameVec E H Γ 0 a ζ A 2 = 0 := by
    intro A
    have h1 := hEval A 0 1
    simpa [metricPair] using h1
  have hEvalTest : ∀ (A B : SpinIndex),
      curvedConormalFrameVec E H Γ 0 a ζ A B.castSucc =
        if A = 0 ∧ B = 1 then -1 else if A = 1 ∧ B = 0 then 1 else 0 := by
    intro A B
    rw [hTest A B]
    fin_cases A <;> fin_cases B <;> cases a <;>
      simp [A'₀, metricPair, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        FixedTangent.metric, FixedTangent.epsilonLower, FixedTangent.epsilonUpper, alphaPiUp,
        alphaPiLow, Pi.single_apply]
  constructor
  · ext m; fin_cases m
    · simpa using hEvalTest 0 0
    · simpa using hEvalTest 0 1
    · exact hTest2 0
  · ext m; fin_cases m
    · simpa using hEvalTest 1 0
    · simpa using hEvalTest 1 1
    · exact hTest2 1

private lemma clc_projCot_same_of_prop {κ : Type}
    {U3 : κ → Set (Fin 3 → ℂ)} {O3 : κ → κ → Set (Fin 3 → ℂ)}
    {φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hAtlas3 : IsHoloAtlas 3 U3 O3 φ3)
    {j : κ} {y : Fin 3 → ℂ} {ξ₁ ξ₂ : Fin 3 → ℂ} {c_sc : ℂ}
    (hy : y ∈ U3 j) (hc : c_sc ≠ 0) (hξ₂ : ξ₂ ≠ 0) (hEq : ξ₁ = c_sc • ξ₂) :
    let l₁ := firstNonzeroFin3 ξ₁
    let l₂ := firstNonzeroFin3 ξ₂
    AtlasSame (projCotO O3 φ3) (projCotPhi φ3)
      ((j, l₁), cotJoin y ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁])
      ((j, l₂), cotJoin y ![ξ₂ (cotIdx1 l₂) / ξ₂ l₂, ξ₂ (cotIdx2 l₂) / ξ₂ l₂]) := by
  intro l₁ l₂
  have hξ₁ : ξ₁ ≠ 0 := by rw [hEq]; exact smul_ne_zero hc hξ₂
  have hl₁ : ξ₁ l₁ ≠ 0 := clc_firstNonzeroFin3_ne_zero hξ₁
  have hl₂ : ξ₂ l₂ ≠ 0 := clc_firstNonzeroFin3_ne_zero hξ₂
  have hCot1 : cotCovector l₁ ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁] = (ξ₁ l₁)⁻¹ • ξ₁ :=
    clc_cotCovector_normalized l₁ ξ₁ hl₁
  have hTrans_id : ∀ v : Fin 3 → ℂ, cotTransform φ3 j j y v = v := by
    intro v
    have hD : fderiv ℂ (φ3 j j) y = ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      have hEqEv : (φ3 j j) =ᶠ[𝓝 y] id := by
        filter_upwards [(hAtlas3.1 j).mem_nhds hy] with u hu
        exact (hAtlas3.2.2.1 j).2 u hu
      exact ((hasFDerivAt_id y).congr_of_eventuallyEq hEqEv).fderiv
    ext a
    simp only [cotTransform, (hAtlas3.2.2.1 j).2 y hy]
    have hProj : ∀ b : Fin 3, fderiv ℂ (fun u => φ3 j j u b) y (Pi.single a 1) = if b = a then 1 else 0 := by
      intro b
      have hd : HasFDerivAt (fun u => φ3 j j u b)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) b).comp (fderiv ℂ (φ3 j j) y)) y :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) b).hasFDerivAt.comp y
          (((hAtlas3.2.2.2.1 j j).differentiableAt ((hAtlas3.2.1 j j).1.mem_nhds
            (clc_mem_O_self hAtlas3 hy))).hasFDerivAt)
      rw [hd.fderiv, hD]
      simp [Pi.single_apply, eq_comm]
    simp only [hProj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hBase : cotBase (cotJoin y ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁]) = y := by
    ext m; fin_cases m <;> rfl
  have hSlope : cotSlope (cotJoin y ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁]) =
      ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁] := by
    ext m; fin_cases m <;> rfl
  have hξ₁_l₂ : ξ₁ l₂ ≠ 0 := by rw [hEq]; exact mul_ne_zero hc hl₂
  have hξ₂_l₁ : ξ₂ l₁ ≠ 0 := by
    rw [hEq] at hl₁; exact right_ne_zero_of_mul hl₁
  refine ⟨?_, ?_⟩
  · change cotBase (cotJoin y ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁]) ∈ O3 j j ∧
      cotTransform φ3 j j (cotBase (cotJoin y ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁]))
        (cotCovector l₁ (cotSlope (cotJoin y ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁]))) l₂ ≠ 0
    rw [hBase, hSlope, hTrans_id, hCot1]
    exact ⟨clc_mem_O_self hAtlas3 hy, mul_ne_zero (inv_ne_zero hl₁) hξ₁_l₂⟩
  · change projCotPhi φ3 (j, l₁) (j, l₂) _ = _
    simp only [projCotPhi, hBase, hSlope, hTrans_id, hCot1, (hAtlas3.2.2.1 j).2 y hy]
    congr 1
    ext m; fin_cases m <;> simp [hEq] <;> field_simp [hl₁, hl₂, hc, hξ₂_l₁]

private lemma clc_central_sky_cotTransform_prop
    (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (R₀ r : ℝ) (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    {b₁ b₂ : Bool} {z₁ z₂ : ℂ}
    (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1)
    (hU₁ : H (!b₁) (0, -z₁) ∈ U3 (!b₁))
    (hBaseSame : AtlasSame O3 φ3 (!b₁, H (!b₁) (0, -z₁)) (!b₂, H (!b₂) (0, -z₂)))
    (hP1_2 : P1Same b₁ z₁ b₂ z₂) :
    ∃ c_tr : ℂ, c_tr ≠ 0 ∧ ∀ u v : ℂ,
      cotTransform φ3 (!b₁) (!b₂) (H (!b₁) (0, -z₁)) ![u, v, 0] = c_tr • ![u, v, 0] := by
  have hAtlas3 := hQuot.2.2.1
  have hH2_val := (hQuot.2.2.2.2.2.2.2.2.2.2.2.2.1 (!b₂) (-z₂)
    (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))).1
  have hH1_d := (hQuot.2.2.2.2.2.2.2.2.2.2.2.2.1 (!b₁) (-z₁)
    (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))).2
  have hH2_d := (hQuot.2.2.2.2.2.2.2.2.2.2.2.2.1 (!b₂) (-z₂)
    (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))).2
  by_cases heq2 : b₁ = b₂
  · refine ⟨1, one_ne_zero, fun u v => ?_⟩
    rw [one_smul, heq2]
    have hyU : H (!b₂) (0, -z₁) ∈ U3 (!b₂) := by rwa [← heq2]
    have hD : fderiv ℂ (φ3 (!b₂) (!b₂)) (H (!b₂) (0, -z₁)) = ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      have hEqEv : (φ3 (!b₂) (!b₂)) =ᶠ[𝓝 (H (!b₂) (0, -z₁))] id := by
        filter_upwards [(hAtlas3.1 (!b₂)).mem_nhds hyU] with z hz
        exact (hAtlas3.2.2.1 (!b₂)).2 z hz
      exact ((hasFDerivAt_id _).congr_of_eventuallyEq hEqEv).fderiv
    ext a
    simp only [cotTransform, (hAtlas3.2.2.1 (!b₂)).2 _ hyU]
    have hProj : ∀ b : Fin 3, fderiv ℂ (fun z => φ3 (!b₂) (!b₂) z b) (H (!b₂) (0, -z₁)) (Pi.single a 1) =
        if b = a then 1 else 0 := by
      intro b
      have hd : HasFDerivAt (fun z => φ3 (!b₂) (!b₂) z b)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) b).comp
            (fderiv ℂ (φ3 (!b₂) (!b₂)) (H (!b₂) (0, -z₁)))) (H (!b₂) (0, -z₁)) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) b).hasFDerivAt.comp _
          (((hAtlas3.2.2.2.1 (!b₂) (!b₂)).differentiableAt
            ((hAtlas3.2.1 (!b₂) (!b₂)).1.mem_nhds (clc_mem_O_self hAtlas3 hyU))).hasFDerivAt)
      rw [hd.fderiv, hD]; simp [Pi.single_apply, eq_comm]
    simp only [hProj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hOpp : z₁ ≠ 0 ∧ z₂ = z₁⁻¹ := by
      rcases hP1_2 with ⟨h1, _⟩ | ⟨_, h2, h3⟩
      · exact absurd h1 heq2
      · exact ⟨h2, h3⟩
    have hNot2 : (!b₂) = !(!b₁) := by cases b₁ <;> cases b₂ <;> simp at heq2 ⊢
    have hNot1 : (!(!b₂)) = !b₁ := by cases b₁ <;> cases b₂ <;> simp at heq2 ⊢
    refine ⟨-z₁, neg_ne_zero.mpr hOpp.1, fun u v => ?_⟩
    have hBS2 : φ3 (!b₁) (!b₂) (H (!b₁) (0, -z₁)) = H (!b₂) (0, -z₂) := hBaseSame.2
    have hO21 : H (!b₂) (0, -z₂) ∈ O3 (!b₂) (!b₁) := by
      rw [← hBS2]; exact hAtlas3.2.2.2.2.1 _ _ hBaseSame.1
    have hφD : DifferentiableAt ℂ (φ3 (!b₂) (!b₁)) (H (!b₂) (0, -z₂)) :=
      (hAtlas3.2.2.2.1 (!b₂) (!b₁)).differentiableAt ((hAtlas3.2.1 (!b₂) (!b₁)).1.mem_nhds hO21)
    have hEqChain : ∀ dx : Point,
        fderiv ℂ (φ3 (!b₂) (!b₁)) (H (!b₂) (0, -z₂)) (fderiv ℂ (H (!b₂)) (0, -z₂) (dx, 0)) =
        fderiv ℂ (H (!b₁)) (0, -z₁) (dx, 0) := by
      intro dx
      rcases hQuot.2.2.2.2.2.2.1 with ⟨rH, hrH_gt, _, hH_props⟩
      have hHD2 : DifferentiableAt ℂ (fun x => H (!b₂) (x, -z₂)) 0 :=
        ((hH_props (!b₂)).1 (0, -z₂) ⟨mem_ball_self (by linarith [hQuot.1, hrH_gt]),
          mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith)⟩).differentiableAt.comp
          (f := fun x : Point => (x, -z₂)) 0 (differentiableAt_id.prodMk (differentiableAt_const _))
      have hHD1 : DifferentiableAt ℂ (fun x => H (!b₁) (x, -z₁)) 0 :=
        ((hH_props (!b₁)).1 (0, -z₁) ⟨mem_ball_self (by linarith [hQuot.1, hrH_gt]),
          mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith)⟩).differentiableAt.comp
          (f := fun x : Point => (x, -z₁)) 0 (differentiableAt_id.prodMk (differentiableAt_const _))
      have hEqEv : (fun x => φ3 (!b₂) (!b₁) (H (!b₂) (x, -z₂))) =ᶠ[𝓝 (0 : Point)]
          (fun x => H (!b₁) (x, -z₁)) := by
        have hBall : ball (0 : Point) (r / 4) ∈ 𝓝 (0 : Point) := ball_mem_nhds 0 (by linarith [hQuot.1])
        filter_upwards [hBall] with x hx
        have hlp : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r :=
          (clc_toLp_norm_le_two_mul x).trans_lt (by linarith [mem_ball_zero_iff.mp hx, hQuot.1])
        have hU2 : H (!b₂) (x, -z₂) ∈ U3 (!b₂) :=
          (hQuot.2.2.2.2.2.2.2.2.2.2.1 x (!b₂) (-z₂) hlp (by rw [norm_neg]; linarith)).1
        have hU1 : H (!b₁) (x, -z₁) ∈ U3 (!b₁) :=
          (hQuot.2.2.2.2.2.2.2.2.2.2.1 x (!b₁) (-z₁) hlp (by rw [norm_neg]; linarith)).1
        have hInv : (-z₂)⁻¹ = -z₁ := by rw [hOpp.2, inv_neg, inv_inv]
        have hCrit := hQuot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (!b₂) (x, -z₂) hlp
          (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))
          (neg_ne_zero.mpr (by rw [hOpp.2]; exact inv_ne_zero hOpp.1))
          (mem_ball_zero_iff.mpr (by rw [hInv, norm_neg]; linarith))
          hU2 (by rw [hNot1]; simp only [alphaChartSwap, hInv]; exact hU1)
        simpa only [hNot1, alphaChartSwap, hInv] using hCrit.2
      have hComp := (hφD.hasFDerivAt.comp (f := fun x => H (!b₂) (x, -z₂)) 0 hHD2.hasFDerivAt).congr_of_eventuallyEq hEqEv.symm
      have hUniq := hComp.unique hHD1.hasFDerivAt
      have hApp := congrArg (fun L : Point →L[ℂ] (Fin 3 → ℂ) => L dx) hUniq
      have hD2_eq : fderiv ℂ (fun x => H (!b₂) (x, -z₂)) 0 dx = fderiv ℂ (H (!b₂)) (0, -z₂) (dx, 0) := by
        have h1 : HasFDerivAt (fun x => H (!b₂) (x, -z₂))
            ((fderiv ℂ (H (!b₂)) (0, -z₂)).comp ((ContinuousLinearMap.id ℂ Point).prod (0 : Point →L[ℂ] ℂ))) 0 :=
          ((hH_props (!b₂)).1 (0, -z₂) ⟨mem_ball_self (by linarith [hQuot.1, hrH_gt]),
            mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith)⟩).differentiableAt.hasFDerivAt.comp
            (f := fun x : Point => (x, -z₂)) 0 ((hasFDerivAt_id (0 : Point)).prodMk (hasFDerivAt_const (-z₂) (0 : Point)))
        rw [h1.fderiv]; rfl
      have hD1_eq : fderiv ℂ (fun x => H (!b₁) (x, -z₁)) 0 dx = fderiv ℂ (H (!b₁)) (0, -z₁) (dx, 0) := by
        have h1 : HasFDerivAt (fun x => H (!b₁) (x, -z₁))
            ((fderiv ℂ (H (!b₁)) (0, -z₁)).comp ((ContinuousLinearMap.id ℂ Point).prod (0 : Point →L[ℂ] ℂ))) 0 :=
          ((hH_props (!b₁)).1 (0, -z₁) ⟨mem_ball_self (by linarith [hQuot.1, hrH_gt]),
            mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith)⟩).differentiableAt.hasFDerivAt.comp
            (f := fun x : Point => (x, -z₁)) 0 ((hasFDerivAt_id (0 : Point)).prodMk (hasFDerivAt_const (-z₁) (0 : Point)))
        rw [h1.fderiv]; rfl
      simpa only [ContinuousLinearMap.comp_apply, hD2_eq, hD1_eq] using hApp
    have hD_e01 : ∀ (k : Fin 2),
        fderiv ℂ (φ3 (!b₂) (!b₁)) (H (!b₂) (0, -z₂)) (Pi.single k.castSucc 1) =
          (-z₁) • Pi.single k.castSucc 1 := by
      intro k
      let A'₀ : SpinIndex := if !b₂ then 1 else 0
      have hPi2 : alphaPiLow (!b₂) (-z₂) A'₀ = 1 := by cases b₂ <;> simp [A'₀, alphaPiLow]
      have hPi1 : alphaPiLow (!b₁) (-z₁) A'₀ = -z₁ := by
        have hSwap := clc_alphaPiLow_swap (!b₁) (neg_ne_zero.mpr hOpp.1) A'₀
        have hL : alphaPiLow (!(!b₁)) (-z₁)⁻¹ A'₀ = 1 := by
          rw [← hNot2, show (-z₁)⁻¹ = -z₂ by rw [hOpp.2, inv_neg]]
          exact hPi2
        rw [hL] at hSwap
        calc alphaPiLow (!b₁) (-z₁) A'₀
            = (-z₁) * ((-z₁)⁻¹ * alphaPiLow (!b₁) (-z₁) A'₀) := by
                rw [← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hOpp.1), one_mul]
          _ = (-z₁) * 1 := by rw [← hSwap]
          _ = -z₁ := mul_one _
      have h1 := hEqChain (Pi.single (k, A'₀) 1)
      rw [hH2_d, hH1_d] at h1
      have hv2 : ![∑ A', (Pi.single (k, A'₀) (1 : ℂ) : Point) (0, A') * alphaPiLow (!b₂) (-z₂) A',
          ∑ A', (Pi.single (k, A'₀) (1 : ℂ) : Point) (1, A') * alphaPiLow (!b₂) (-z₂) A', 0] =
          Pi.single k.castSucc (1 : ℂ) := by
        ext m; fin_cases k <;> fin_cases m <;> simp [Pi.single_apply, hPi2]
      have hv1 : ![∑ A', (Pi.single (k, A'₀) (1 : ℂ) : Point) (0, A') * alphaPiLow (!b₁) (-z₁) A',
          ∑ A', (Pi.single (k, A'₀) (1 : ℂ) : Point) (1, A') * alphaPiLow (!b₁) (-z₁) A', 0] =
          (-z₁) • Pi.single k.castSucc (1 : ℂ) := by
        ext m; fin_cases k <;> fin_cases m <;> simp [Pi.single_apply, hPi1]
      rw [hv2, hv1] at h1
      exact h1
    have hD_e2_01 : ∀ b : Fin 2,
        fderiv ℂ (fun z => φ3 (!b₂) (!b₁) z b.castSucc) (H (!b₂) (0, -z₂)) (Pi.single 2 1) = 0 := by
      intro b
      have hConst : (fun ζ' : ℂ => φ3 (!b₂) (!b₁) ![0, 0, ζ'] b.castSucc) =ᶠ[𝓝 (-z₂)] fun _ => 0 := by
        have h1 : ∀ᶠ ζ' : ℂ in 𝓝 (-z₂), ‖ζ'‖ < 4 / 3 :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds
            (by change ‖-z₂‖ < 4 / 3; rw [norm_neg]; linarith)
        have hnz2 : -z₂ ≠ 0 := neg_ne_zero.mpr (by rw [hOpp.2]; exact inv_ne_zero hOpp.1)
        have h2 : ∀ᶠ ζ' : ℂ in 𝓝 (-z₂), ζ' ≠ 0 := isOpen_ne.mem_nhds hnz2
        have h3 : ∀ᶠ ζ' : ℂ in 𝓝 (-z₂), ‖ζ'⁻¹‖ < 4 / 3 :=
          (continuousAt_inv₀ hnz2).norm.eventually (Iio_mem_nhds (by
            dsimp only; rw [hOpp.2, inv_neg, inv_inv, norm_neg]; linarith))
        filter_upwards [h1, h2, h3] with ζ' hζ'1 hζ'nz hζ'3
        have hx0_lp : ‖(WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index)‖ < r := by
          simpa using hQuot.1
        have hH2z := (hQuot.2.2.2.2.2.2.2.2.2.2.2.2.1 (!b₂) ζ' (mem_ball_zero_iff.mpr (by linarith))).1
        have hH1z := (hQuot.2.2.2.2.2.2.2.2.2.2.2.2.1 (!b₁) ζ'⁻¹ (mem_ball_zero_iff.mpr (by linarith))).1
        have hU2z := (hQuot.2.2.2.2.2.2.2.2.2.2.1 0 (!b₂) ζ' hx0_lp hζ'1).1
        have hU1z := (hQuot.2.2.2.2.2.2.2.2.2.2.1 0 (!b₁) ζ'⁻¹ hx0_lp hζ'3).1
        have hCrit := hQuot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (!b₂) (0, ζ') hx0_lp
          (mem_ball_zero_iff.mpr (by linarith)) hζ'nz
          (mem_ball_zero_iff.mpr (by linarith)) hU2z (by rw [hNot1]; exact hU1z)
        have hEq : φ3 (!b₂) (!b₁) ![0, 0, ζ'] = ![0, 0, ζ'⁻¹] := by
          rw [← hH2z, ← hH1z]; simpa only [hNot1, alphaChartSwap] using hCrit.2
        rw [hEq]; fin_cases b <;> rfl
      let line : ℂ → (Fin 3 → ℂ) := fun ζ' => ![0, 0, ζ']
      have hLineD : HasDerivAt line (Pi.single 2 (1 : ℂ)) (-z₂) := by
        rw [clc_hasDerivAt_pi]; intro m; fin_cases m
        · simpa [line] using hasDerivAt_const (-z₂) (0 : ℂ)
        · simpa [line] using hasDerivAt_const (-z₂) (0 : ℂ)
        · simpa [line] using hasDerivAt_id' (-z₂)
      have hProjD : HasFDerivAt (fun z => φ3 (!b₂) (!b₁) z b.castSucc)
          (fderiv ℂ (fun z => φ3 (!b₂) (!b₁) z b.castSucc) (H (!b₂) (0, -z₂))) (line (-z₂)) := by
        have hL0 : line (-z₂) = H (!b₂) (0, -z₂) := hH2_val.symm
        rw [hL0]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) b.castSucc).hasFDerivAt.comp _ hφD.hasFDerivAt).differentiableAt.hasFDerivAt
      have hComp0 := (hProjD.comp_hasDerivAt (-z₂) hLineD).congr_of_eventuallyEq hConst.symm
      exact hComp0.unique (hasDerivAt_const (-z₂) (0 : ℂ))
    have hProjApply : ∀ (b : Fin 3) (v : Fin 3 → ℂ),
        fderiv ℂ (fun z => φ3 (!b₂) (!b₁) z b) (H (!b₂) (0, -z₂)) v =
          fderiv ℂ (φ3 (!b₂) (!b₁)) (H (!b₂) (0, -z₂)) v b := by
      intro b v
      have hd : HasFDerivAt (fun z => φ3 (!b₂) (!b₁) z b)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) b).comp
            (fderiv ℂ (φ3 (!b₂) (!b₁)) (H (!b₂) (0, -z₂)))) (H (!b₂) (0, -z₂)) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) b).hasFDerivAt.comp _ hφD.hasFDerivAt
      rw [hd.fderiv]; rfl
    ext a
    simp only [cotTransform, hBS2, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, add_zero]
    fin_cases a
    · change u * fderiv ℂ (fun z => φ3 (!b₂) (!b₁) z 0) (H (!b₂) (0, -z₂)) (Pi.single 0 1) +
        v * fderiv ℂ (fun z => φ3 (!b₂) (!b₁) z 1) (H (!b₂) (0, -z₂)) (Pi.single 0 1) = -z₁ * u
      rw [hProjApply 0, hProjApply 1]
      have h0 := hD_e01 0
      simp only [Fin.castSucc_zero] at h0
      rw [h0]; simp; ring
    · change u * fderiv ℂ (fun z => φ3 (!b₂) (!b₁) z 0) (H (!b₂) (0, -z₂)) (Pi.single 1 1) +
        v * fderiv ℂ (fun z => φ3 (!b₂) (!b₁) z 1) (H (!b₂) (0, -z₂)) (Pi.single 1 1) = -z₁ * v
      rw [hProjApply 0, hProjApply 1]
      have h1 := hD_e01 1
      simp only [Fin.castSucc_one] at h1
      rw [h1]; simp; ring
    · change u * fderiv ℂ (fun z => φ3 (!b₂) (!b₁) z 0) (H (!b₂) (0, -z₂)) (Pi.single 2 1) +
        v * fderiv ℂ (fun z => φ3 (!b₂) (!b₁) z 1) (H (!b₂) (0, -z₂)) (Pi.single 2 1) = -z₁ * 0
      have he0 := hD_e2_01 0
      have he1 := hD_e2_01 1
      simp only [Fin.castSucc_zero] at he0
      simp only [Fin.castSucc_one] at he1
      rw [he0, he1]; simp

private lemma clc_central_sky_injective
    (hTrans : T_holo_atlas_same_trans)
    (h : MetricField) (E F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ₀ R K T R₀ r : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hF0 : F 0 = 1)
    (hHit : IsHitFlowData h F γ ρ₀ R K T)
    (hTrans5 : IsHitTransition F γ T R (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)))
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    {r_s : ℝ} (hr_s : 0 < r_s)
    (hSubm : IsAlphaSubmersion (fun i => canonChart R i)
      (fun i j => hitOverlap F γ T R i j) (hitTransition F γ T R (Equiv.refl _))
      (hilbertForm h F (Equiv.refl _)) U3 O3 φ3
      (fun i => {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4})
      (curvedAlphaSubmersion (Equiv.refl _) H))
    (hAnn : ∀ (i : Bool × Bool) (y : Fin 5 → ℂ) (j : Bool),
      y ∈ ({w : Fin 5 → ℂ | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}) →
      AtlasInChart O3 (curvedAlphaSubmersion (Equiv.refl _) H (i, y)) j →
      let ξ := annihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) i y j
      ξ ≠ 0 ∧ IsAnnihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) i y j ξ ∧
      ∀ ξ' : Fin 3 → ℂ, IsAnnihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) i y j ξ' → ξ' = ξ) :
    let K_sky : (Bool × Bool) → Set (Fin 5 → ℂ) :=
      fun _ => {w | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1}
    let CPlus := annihilatorMap (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H)
    ∀ (i₁ i₂ : Bool × Bool) (w₁ : Fin 5 → ℂ), w₁ ∈ K_sky i₁ →
      ∀ (w₂ : Fin 5 → ℂ), w₂ ∈ K_sky i₂ →
      AtlasSame (projCotO O3 φ3) (projCotPhi φ3) (CPlus (i₁, w₁)) (CPlus (i₂, w₂)) →
      AtlasSame (fun i j => hitOverlap F γ T R i j) (hitTransition F γ T R (Equiv.refl _)) (i₁, w₁) (i₂, w₂) := by
  intro K_sky CPlus i₁ i₂ w₁ hw₁ w₂ hw₂ hSameC
  have hAtlas3 := hQuot.2.2.1
  have hHit0 : ∀ (i : Bool × Bool) (w : Fin 5 → ℂ), w ∈ K_sky i → hitBase i w = 0 := by
    intro i w hw; ext ⟨A, A'⟩; rcases i with ⟨c₁, c₂⟩
    cases c₁ <;> cases c₂ <;> fin_cases A <;> fin_cases A' <;>
      simp [hitBase, p1Hat, p1Other, hw.1, hw.2.1, hw.2.2.1]
  have hMemV : ∀ (i : Bool × Bool) (w : Fin 5 → ℂ), w ∈ K_sky i →
      ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4 := by
    intro i w hw
    rw [hHit0 i w hw, norm_zero]
    exact ⟨hr_s, by linarith [hw.2.2.2.1], by linarith [hw.2.2.2.2]⟩
  -- Explicit annihilator covector at w ∈ K_sky i is s_i • ![λ 1, -λ 0, 0] with s_i = ± 1!
  have hAnnK : ∀ (i : Bool × Bool) (w : Fin 5 → ℂ), w ∈ K_sky i →
      annihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3
        (curvedAlphaSubmersion (Equiv.refl _) H) i w (!i.2) =
      (if i.2 then (1 : ℂ) else -1) • ![p1Spinor i.1 (w 3) 1, -p1Spinor i.1 (w 3) 0, 0] := by
    intro i w hw
    have hV := hMemV i w hw
    have hIn : AtlasInChart O3 (curvedAlphaSubmersion (Equiv.refl _) H (i, w)) (!i.2) :=
      clc_atlasInChart_self hAtlas3 (hSubm.2.1 i w hV)
    have hUniq := (hAnn i w (!i.2) hV hIn).2.2
    symm
    apply hUniq
    intro δ
    have hH0 := (hQuot.2.2.2.2.2.2.2.2.2.2.2.2.1 (!i.2) (-w 4)
      (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2.2.2]))).2
    -- Compute fderiv of atlasCoord φ3 (ρPlus (i, w')) (!i.2) at w
    have hD : fderiv ℂ (fun w' => atlasCoord φ3 (curvedAlphaSubmersion (Equiv.refl _) H (i, w')) (!i.2)) w δ =
        ![∑ A', hitBase i δ (0, A') * alphaPiLow (!i.2) (-w 4) A',
          ∑ A', hitBase i δ (1, A') * alphaPiLow (!i.2) (-w 4) A', -δ 4] := by
      rcases hQuot.2.2.2.2.2.2.1 with ⟨rH, hrH_gt, _, hH_props⟩
      have hMem : (hitBase i w, -w 4) ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 :=
        ⟨mem_ball_zero_iff.mpr (by rw [hHit0 i w hw, norm_zero]; linarith [hQuot.1]),
          mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith [hw.2.2.2.2])⟩
      obtain ⟨L, hL, _⟩ := clc_hitBase_linear i
      let M : (Fin 5 → ℂ) →L[ℂ] (Point × ℂ) :=
        L.prod (-(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4))
      have hM : ∀ u, M u = (hitBase i u, -u 4) := fun u => by simp [M, hL]
      have hHD : HasFDerivAt (H (!i.2)) (fderiv ℂ (H (!i.2)) (hitBase i w, -w 4)) (M w) := by
        rw [hM w]; exact ((hH_props (!i.2)).1 _ hMem).differentiableAt.hasFDerivAt
      have hComp : HasFDerivAt (fun w' => H (!i.2) (hitBase i w', -w' 4))
          ((fderiv ℂ (H (!i.2)) (hitBase i w, -w 4)).comp M) w := by
        have h1 := hHD.comp w (M.hasFDerivAt (x := w))
        simpa only [Function.comp_def, hM] using h1
      have hEqEv : (fun w' => atlasCoord φ3 (curvedAlphaSubmersion (Equiv.refl _) H (i, w')) (!i.2)) =ᶠ[𝓝 w]
          (fun w' => H (!i.2) (hitBase i w', -w' 4)) := by
        filter_upwards [(hSubm.1 i).1.mem_nhds hV] with w' hw'
        have hU' : H (!i.2) (hitBase i w', -w' 4) ∈ U3 (!i.2) := hSubm.2.1 i w' hw'
        exact (hAtlas3.2.2.1 (!i.2)).2 _ hU'
      rw [(hComp.congr_of_eventuallyEq hEqEv).fderiv, ContinuousLinearMap.comp_apply,
        hM, hHit0 i w hw, hH0]
    rw [hD]
    -- Compare with hilbertForm h F e i w δ at hitBase = 0, F 0 = 1, h 0 = metric!
    have hα : hilbertForm h F (Equiv.refl _) i w δ =
        metricPair FixedTangent.metric (nullDir i (w 3, w 4)) (hitBase i δ) := by
      have h0 := hHit0 i w hw
      have hF0m : canonDir F i w = nullDir i (w 3, w 4) := by
        simp [canonDir, hitDir, h0, hF0]
      have hMetric0 : h 0 = FixedTangent.metric := by
        have hOrth := (hHit.2.2.2.2.2.1.2 0 (mem_ball_self hHit.1)).2.1
        rw [hF0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hOrth
        exact hOrth
      unfold hilbertForm hilbertCovec metricPair Matrix.mulVec dotProduct
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Equiv.refl_apply, h0, hF0m, hMetric0]
      have hCoord : ∀ q : Index, hitCoordCLM i q δ = hitBase i δ q := by
        intro q; unfold hitCoordCLM hitBase; split_ifs <;> rfl
      simp_rw [hCoord, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hα]
    rcases i with ⟨c₁, c₂⟩
    cases c₁ <;> cases c₂ <;>
      simp [Fin.sum_univ_three, Fin.sum_univ_two, metricPair, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, FixedTangent.metric, FixedTangent.epsilonLower, p1Spinor, p1Hat,
        nullDir, alphaPiLow] <;> ring
  -- Step 1: Project to Z_+ to deduce P1Same i₁.2 (w₁ 4) i₂.2 (w₂ 4)!
  have hBaseSame : AtlasSame O3 φ3
      (!i₁.2, H (!i₁.2) (0, -w₁ 4)) (!i₂.2, H (!i₂.2) (0, -w₂ 4)) := by
    have h1 := hSameC.1.1
    have h2 := congrArg cotBase hSameC.2
    simp only [CPlus, annihilatorMap, curvedAlphaSubmersion, Equiv.refl_apply, hHit0 i₁ w₁ hw₁,
      hHit0 i₂ w₂ hw₂, projCotPhi] at h1 h2
    have hCB : ∀ (y : Fin 3 → ℂ) (p : Fin 2 → ℂ), cotBase (cotJoin y p) = y :=
      fun y p => by ext m; fin_cases m <;> rfl
    simp only [hCB] at h1 h2
    exact ⟨h1, h2⟩
  have hP1_2 : P1Same i₁.2 (w₁ 4) i₂.2 (w₂ 4) := by
    have hx0_lp : ‖(WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index)‖ < r := by
      simpa using hQuot.1
    have hℓ1 := (hQuot.2.2.2.2.2.2.2.2.2.2.1 0 (!i₁.2) (-w₁ 4) hx0_lp (by rw [norm_neg]; linarith [hw₁.2.2.2.2]))
    have hℓ2 := (hQuot.2.2.2.2.2.2.2.2.2.2.1 0 (!i₂.2) (-w₂ 4) hx0_lp (by rw [norm_neg]; linarith [hw₂.2.2.2.2]))
    have hℓSame : AtlasSame O3 φ3 (ℓ 0 (!i₁.2) (-w₁ 4)) (ℓ 0 (!i₂.2) (-w₂ 4)) := by
      have hS1 : AtlasSame O3 φ3 (ℓ 0 (!i₁.2) (-w₁ 4)) (!i₁.2, H (!i₁.2) (0, -w₁ 4)) :=
        ⟨hℓ1.2.1, hℓ1.2.2⟩
      have hS2 : AtlasSame O3 φ3 (!i₂.2, H (!i₂.2) (0, -w₂ 4)) (ℓ 0 (!i₂.2) (-w₂ 4)) := by
        have h := hAtlas3.2.2.2.2.1 _ _ hℓ2.2.1
        have hinv := hAtlas3.2.2.2.2.2.1 _ _ _ hℓ2.2.1
        rw [← hℓ2.2.2]; exact ⟨h, hinv⟩
      exact hTrans hAtlas3 hS1 (hTrans hAtlas3 hBaseSame hS2)
    exact clc_p1Same_neg_not.mp ((hQuot.2.2.2.2.2.2.2.2.2.2.2.1 0 hx0_lp).1 (!i₁.2) (-w₁ 4) (!i₂.2) (-w₂ 4) |>.mpr hℓSame)
  -- Step 2: Compare covectors to deduce P1Same i₁.1 (w₁ 3) i₂.1 (w₂ 3)!
  have hP1_1 : P1Same i₁.1 (w₁ 3) i₂.1 (w₂ 3) := by
    let ξ₁ := annihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) i₁ w₁ (!i₁.2)
    let ξ₂ := annihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) i₂ w₂ (!i₂.2)
    have hξ₁_eq : ξ₁ = (if i₁.2 then (1 : ℂ) else -1) • ![p1Spinor i₁.1 (w₁ 3) 1, -p1Spinor i₁.1 (w₁ 3) 0, 0] :=
      hAnnK i₁ w₁ hw₁
    have hξ₂_eq : ξ₂ = (if i₂.2 then (1 : ℂ) else -1) • ![p1Spinor i₂.1 (w₂ 3) 1, -p1Spinor i₂.1 (w₂ 3) 0, 0] :=
      hAnnK i₂ w₂ hw₂
    have hξ₁_nz : ξ₁ ≠ 0 :=
      (hAnn i₁ w₁ (!i₁.2) (hMemV i₁ w₁ hw₁) (clc_atlasInChart_self hAtlas3 (hSubm.2.1 i₁ w₁ (hMemV i₁ w₁ hw₁)))).1
    have hξ₂_nz : ξ₂ ≠ 0 :=
      (hAnn i₂ w₂ (!i₂.2) (hMemV i₂ w₂ hw₂) (clc_atlasInChart_self hAtlas3 (hSubm.2.1 i₂ w₂ (hMemV i₂ w₂ hw₂)))).1
    have hl₁ := clc_firstNonzeroFin3_ne_zero hξ₁_nz
    have hl₂ := clc_firstNonzeroFin3_ne_zero hξ₂_nz
    let l₁ := firstNonzeroFin3 ξ₁
    let l₂ := firstNonzeroFin3 ξ₂
    have hCov1 : cotCovector l₁ ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁] = (ξ₁ l₁)⁻¹ • ξ₁ :=
      clc_cotCovector_normalized l₁ ξ₁ hl₁
    have hCov2 : cotCovector l₂ ![ξ₂ (cotIdx1 l₂) / ξ₂ l₂, ξ₂ (cotIdx2 l₂) / ξ₂ l₂] = (ξ₂ l₂)⁻¹ • ξ₂ :=
      clc_cotCovector_normalized l₂ ξ₂ hl₂
    have hU₁ : H (!i₁.2) (0, -w₁ 4) ∈ U3 (!i₁.2) := by
      have h1 := hSubm.2.1 i₁ w₁ (hMemV i₁ w₁ hw₁)
      simpa only [curvedAlphaSubmersion, Equiv.refl_apply, hHit0 i₁ w₁ hw₁] using h1
    obtain ⟨c_tr, hc_trNZ, hCT⟩ :=
      clc_central_sky_cotTransform_prop h E R₀ r U3 O3 φ3 Ψ H Γ ℓ hQuot
        hw₁.2.2.2.2 hw₂.2.2.2.2 hU₁ hBaseSame hP1_2
    -- Use hSameC to compare the transported covector with ξ₂!
    have hCB : ∀ (y : Fin 3 → ℂ) (p : Fin 2 → ℂ), cotBase (cotJoin y p) = y :=
      fun y p => by ext m; fin_cases m <;> rfl
    have hCS : ∀ (y : Fin 3 → ℂ) (p : Fin 2 → ℂ), cotSlope (cotJoin y p) = p :=
      fun y p => by ext m; fin_cases m <;> rfl
    have hTrans_ξ1 : cotTransform φ3 (!i₁.2) (!i₂.2) (H (!i₁.2) (0, -w₁ 4))
        (cotCovector l₁ ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁]) =
        ((ξ₁ l₁)⁻¹ * (if i₁.2 then (1 : ℂ) else -1) * c_tr) • ![p1Spinor i₁.1 (w₁ 3) 1, -p1Spinor i₁.1 (w₁ 3) 0, 0] := by
      rw [hCov1, hξ₁_eq]
      have hLin : ∀ (s : ℂ) (ξ : Fin 3 → ℂ),
          cotTransform φ3 (!i₁.2) (!i₂.2) (H (!i₁.2) (0, -w₁ 4)) (s • ξ) =
            s • cotTransform φ3 (!i₁.2) (!i₂.2) (H (!i₁.2) (0, -w₁ 4)) ξ := by
        intro s ξ; ext a; simp only [cotTransform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hLin, hLin, hCT, smul_smul, smul_smul]
    have hSlopeEq := congrArg cotSlope hSameC.2
    have hDenomNZ := hSameC.1.2
    simp only [CPlus, annihilatorMap, curvedAlphaSubmersion, Equiv.refl_apply, hHit0 i₁ w₁ hw₁,
      hHit0 i₂ w₂ hw₂, projCotPhi, hCB, hCS] at hSlopeEq hDenomNZ
    change cotTransform φ3 (!i₁.2) (!i₂.2) (H (!i₁.2) (0, -w₁ 4))
      (cotCovector l₁ ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁]) l₂ ≠ 0 at hDenomNZ
    let ξ' := cotTransform φ3 (!i₁.2) (!i₂.2) (H (!i₁.2) (0, -w₁ 4))
      (cotCovector l₁ ![ξ₁ (cotIdx1 l₁) / ξ₁ l₁, ξ₁ (cotIdx2 l₁) / ξ₁ l₁])
    have hProp : (ξ' l₂)⁻¹ • ξ' = (ξ₂ l₂)⁻¹ • ξ₂ := by
      have hCovEq : cotCovector l₂ ![ξ' (cotIdx1 l₂) / ξ' l₂, ξ' (cotIdx2 l₂) / ξ' l₂] =
          cotCovector l₂ ![ξ₂ (cotIdx1 l₂) / ξ₂ l₂, ξ₂ (cotIdx2 l₂) / ξ₂ l₂] :=
        congrArg (cotCovector l₂) hSlopeEq
      have hLeft : cotCovector l₂ ![ξ' (cotIdx1 l₂) / ξ' l₂, ξ' (cotIdx2 l₂) / ξ' l₂] = (ξ' l₂)⁻¹ • ξ' :=
        clc_cotCovector_normalized l₂ ξ' hDenomNZ
      rw [← hLeft, ← hCov2]; exact hCovEq
    have hProp' : ((ξ' l₂)⁻¹ * ((ξ₁ l₁)⁻¹ * (if i₁.2 then (1 : ℂ) else -1) * c_tr)) •
          ![p1Spinor i₁.1 (w₁ 3) 1, -p1Spinor i₁.1 (w₁ 3) 0, 0] =
        ((ξ₂ l₂)⁻¹ * (if i₂.2 then (1 : ℂ) else -1)) •
          ![p1Spinor i₂.1 (w₂ 3) 1, -p1Spinor i₂.1 (w₂ 3) 0, 0] := by
      have h1 : (ξ' l₂)⁻¹ • ξ' = ((ξ' l₂)⁻¹ * ((ξ₁ l₁)⁻¹ * (if i₁.2 then (1 : ℂ) else -1) * c_tr)) •
          ![p1Spinor i₁.1 (w₁ 3) 1, -p1Spinor i₁.1 (w₁ 3) 0, 0] :=
        (congrArg ((ξ' l₂)⁻¹ • ·) hTrans_ξ1).trans (smul_smul _ _ _)
      have h2 : (ξ₂ l₂)⁻¹ • ξ₂ = ((ξ₂ l₂)⁻¹ * (if i₂.2 then (1 : ℂ) else -1)) •
          ![p1Spinor i₂.1 (w₂ 3) 1, -p1Spinor i₂.1 (w₂ 3) 0, 0] :=
        (congrArg ((ξ₂ l₂)⁻¹ • ·) hξ₂_eq).trans (smul_smul _ _ _)
      exact h1.symm.trans (hProp.trans h2)
    have hEq0 : ((ξ' l₂)⁻¹ * ((ξ₁ l₁)⁻¹ * (if i₁.2 then (1 : ℂ) else -1) * c_tr)) * p1Spinor i₁.1 (w₁ 3) 1 =
        ((ξ₂ l₂)⁻¹ * (if i₂.2 then (1 : ℂ) else -1)) * p1Spinor i₂.1 (w₂ 3) 1 := by
      simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] using congrFun hProp' 0
    have hEq1 : ((ξ' l₂)⁻¹ * ((ξ₁ l₁)⁻¹ * (if i₁.2 then (1 : ℂ) else -1) * c_tr)) * (-p1Spinor i₁.1 (w₁ 3) 0) =
        ((ξ₂ l₂)⁻¹ * (if i₂.2 then (1 : ℂ) else -1)) * (-p1Spinor i₂.1 (w₂ 3) 0) := by
      simpa only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] using congrFun hProp' 1
    -- Cross-multiply to eliminate nonzero scalars: p1Spinor i₁.1 (w₁ 3) 0 * p1Spinor i₂.1 (w₂ 3) 1 = p1Spinor i₁.1 (w₁ 3) 1 * p1Spinor i₂.1 (w₂ 3) 0!
    have hSc1 : (ξ' l₂)⁻¹ * ((ξ₁ l₁)⁻¹ * (if i₁.2 then (1 : ℂ) else -1) * c_tr) ≠ 0 := by
      refine mul_ne_zero (inv_ne_zero hDenomNZ) (mul_ne_zero (mul_ne_zero (inv_ne_zero hl₁) ?_) hc_trNZ)
      cases i₁.2 <;> norm_num
    have hSc2 : (ξ₂ l₂)⁻¹ * (if i₂.2 then (1 : ℂ) else -1) ≠ 0 := by
      refine mul_ne_zero (inv_ne_zero hl₂) ?_
      cases i₂.2 <;> norm_num
    have hCross : p1Spinor i₁.1 (w₁ 3) 0 * p1Spinor i₂.1 (w₂ 3) 1 =
        p1Spinor i₁.1 (w₁ 3) 1 * p1Spinor i₂.1 (w₂ 3) 0 := by
      have hMul : (hSc1_v : ℂ) → (hSc2_v : ℂ) → hSc1_v ≠ 0 → hSc2_v ≠ 0 →
          hSc1_v * p1Spinor i₁.1 (w₁ 3) 1 = hSc2_v * p1Spinor i₂.1 (w₂ 3) 1 →
          hSc1_v * (-p1Spinor i₁.1 (w₁ 3) 0) = hSc2_v * (-p1Spinor i₂.1 (w₂ 3) 0) →
          p1Spinor i₁.1 (w₁ 3) 0 * p1Spinor i₂.1 (w₂ 3) 1 =
            p1Spinor i₁.1 (w₁ 3) 1 * p1Spinor i₂.1 (w₂ 3) 0 := by
        intro s1 s2 hs1 hs2 e0 e1
        have h12 : (s1 * s2) * (p1Spinor i₁.1 (w₁ 3) 0 * p1Spinor i₂.1 (w₂ 3) 1 -
            p1Spinor i₁.1 (w₁ 3) 1 * p1Spinor i₂.1 (w₂ 3) 0) = 0 := by
          linear_combination (-s2 * p1Spinor i₂.1 (w₂ 3) 1) * e1 + (-s2 * p1Spinor i₂.1 (w₂ 3) 0) * e0
        have hsub := (mul_eq_zero.mp h12).resolve_left (mul_ne_zero hs1 hs2)
        exact sub_eq_zero.mp hsub
      exact hMul _ _ hSc1 hSc2 hEq0 hEq1
    rcases i₁ with ⟨a₁, b₁⟩
    rcases i₂ with ⟨a₂, b₂⟩
    cases a₁ <;> cases a₂ <;> simp [p1Spinor, p1Hat] at hCross
    · exact Or.inl ⟨rfl, hCross.symm⟩
    · refine Or.inr ⟨Bool.false_ne_true, ?_, ?_⟩
      · intro h0; rw [h0, zero_mul] at hCross; exact one_ne_zero hCross
      · exact eq_inv_of_mul_eq_one_right hCross.symm
    · refine Or.inr ⟨Bool.false_ne_true.symm, ?_, ?_⟩
      · intro h0; rw [h0, zero_mul] at hCross; exact zero_ne_one hCross
      · exact eq_inv_of_mul_eq_one_right hCross
    · exact Or.inl ⟨rfl, hCross⟩
  -- Step 3: P1Same on BOTH factors + hitBase = 0 gives canonHitAt with τ = 0, hence AtlasSame O5 φ5!
  have hNullProp : ∃ s : ℂ, s ≠ 0 ∧ nullDir i₁ (w₁ 3, w₁ 4) = s • nullDir i₂ (w₂ 3, w₂ 4) := by
    have hF1 : ∃ s₁ : ℂ, s₁ ≠ 0 ∧ ∀ A, p1Spinor i₁.1 (w₁ 3) A = s₁ * p1Spinor i₂.1 (w₂ 3) A := by
      rcases hP1_1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact ⟨1, one_ne_zero, fun A => by rw [h1, h2, one_mul]⟩
      · refine ⟨w₁ 3, h2, fun A => ?_⟩
        cases ha1 : i₁.1 <;> cases ha2 : i₂.1
        · exact absurd (ha1.trans ha2.symm) h1
        · fin_cases A <;> simp [p1Spinor, p1Hat, h3, mul_inv_cancel₀ h2]
        · fin_cases A <;> simp [p1Spinor, p1Hat, h3, mul_inv_cancel₀ h2]
        · exact absurd (ha1.trans ha2.symm) h1
    have hF2 : ∃ s₂ : ℂ, s₂ ≠ 0 ∧ ∀ A', p1Spinor i₁.2 (w₁ 4) A' = s₂ * p1Spinor i₂.2 (w₂ 4) A' := by
      rcases hP1_2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact ⟨1, one_ne_zero, fun A' => by rw [h1, h2, one_mul]⟩
      · refine ⟨w₁ 4, h2, fun A' => ?_⟩
        cases hb1 : i₁.2 <;> cases hb2 : i₂.2
        · exact absurd (hb1.trans hb2.symm) h1
        · fin_cases A' <;> simp [p1Spinor, p1Hat, h3, mul_inv_cancel₀ h2]
        · fin_cases A' <;> simp [p1Spinor, p1Hat, h3, mul_inv_cancel₀ h2]
        · exact absurd (hb1.trans hb2.symm) h1
    obtain ⟨s₁, hs₁, h1⟩ := hF1
    obtain ⟨s₂, hs₂, h2⟩ := hF2
    refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, ?_⟩
    ext ⟨A, A'⟩
    simp only [nullDir, Pi.smul_apply, smul_eq_mul, h1 A, h2 A']
    ring
  obtain ⟨s, hsNZ, hNullEq⟩ := hNullProp
  have hHitAt0 : canonHitAt F γ T (hitBase i₁ w₁) (canonDir F i₁ w₁) i₂ w₂ s 0 := by
    have h01 := hHit0 i₁ w₁ hw₁
    have h02 := hHit0 i₂ w₂ hw₂
    have hkK : ‖canonDir F i₁ w₁‖ < K :=
      hHit.2.2.2.2.2.2.2.1 i₁ (hitBase i₁ w₁) (w₁ 3, w₁ 4)
        (by rw [h01, norm_zero]; exact hHit.1) (by linarith [hw₁.2.2.2.1]) (by linarith [hw₁.2.2.2.2])
    have hGeo0 := hHit.2.2.2.2.2.2.1.2 (hitBase i₁ w₁) (canonDir F i₁ w₁)
      (by rw [h01, norm_zero]; exact hHit.1) hkK
    refine ⟨by rw [norm_zero]; linarith [hHit.1, hHit.2.1], ?_, ?_⟩
    · rw [hGeo0.1, h01, h02]
    · rw [hGeo0.2.1]
      unfold canonDir hitDir
      rw [h01, h02, hNullEq, Matrix.mulVec_smul]
  have hw₁U : w₁ ∈ canonChart R i₁ := (hSubm.1 i₁).2 (hMemV i₁ w₁ hw₁)
  have hw₂U : w₂ ∈ canonChart R i₂ := (hSubm.1 i₂).2 (hMemV i₂ w₂ hw₂)
  have hO5 : w₁ ∈ hitOverlap F γ T R i₁ i₂ := ⟨hw₁U, w₂, hw₂U, s, 0, hHitAt0⟩
  obtain ⟨_, s', τ', hHitTrans, hUniq⟩ := hTrans5 i₁ i₂ w₁ hO5
  exact ⟨hO5, (hUniq w₂ s 0 hw₂U hHitAt0).1.symm⟩

/-! ### Part 6: Main curved `U⁻ = 0` theorem assembly -/

private lemma clc_sky_tube_in_W
    (hSkyConj : T_4_2_sky_canonical_conj)
    (hCentVal : T_4_2_central_sky_branch_value)
    (h : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ) (r_s : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (W : (Bool × Bool) → Set (Fin 5 → ℂ))
    (hHit : IsHitFlowData h F γ ρ₀ R K T)
    (hAtlas5 : IsHoloAtlas 5 (fun i => canonChart R i)
      (fun i j => hitOverlap F γ T R i j) (hitTransition F γ T R (Equiv.refl _)))
    (hHolQ : ∃ W_hol ∈ 𝓝 (0 : MPt), ∀ a b,
      IsAtlasHolOn (fun i j => hitOverlap F γ T R i j) (hitTransition F γ T R (Equiv.refl _))
        (W_hol ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => skyFamily F γ T R (Equiv.refl _) y.1 a b y.2))
    (hSubm : IsAlphaSubmersion (fun i => canonChart R i)
      (fun i j => hitOverlap F γ T R i j) (hitTransition F γ T R (Equiv.refl _))
      (hilbertForm h F (Equiv.refl _)) U3 O3 φ3
      (fun i => {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4})
      (curvedAlphaSubmersion (Equiv.refl _) H))
    (hK_comp : ∀ i : Bool × Bool,
      IsCompact ({w : Fin 5 → ℂ | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1}) ∧
      {w : Fin 5 → ℂ | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1} ⊆
        {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4})
    (hWNb : IsAtlasNbhd (fun i => canonChart R i) (fun i j => hitOverlap F γ T R i j)
      (hitTransition F γ T R (Equiv.refl _)) W
      {p | p.2 ∈ ({w : Fin 5 → ℂ | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1})}) :
    let O5 := fun i j => hitOverlap F γ T R i j
    let φ5 := hitTransition F γ T R (Equiv.refl _)
    let Q5 := skyFamily F γ T R (Equiv.refl _)
    let V_sub : (Bool × Bool) → Set (Fin 5 → ℂ) :=
      fun i => {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      (Q5 x a b z).2 ∈ V_sub (Q5 x a b z).1 ∧ AtlasIn O5 φ5 W (Q5 x a b z) := by
  intro O5 φ5 Q5 V_sub
  let U5 := fun i => canonChart R i
  let K_sky : (Bool × Bool) → Set (Fin 5 → ℂ) :=
    fun _ => {w | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1}
  rcases hHolQ with ⟨W_hol, hWhol, hHolQ_ab⟩
  let U_cov : (Bool × Bool) → Set (Fin 5 → ℂ) :=
    fun c => V_sub c ∩ ⋃ j : Bool × Bool, {w | w ∈ O5 c j ∧ φ5 c j w ∈ W j}
  have hUcov_open : ∀ c, IsOpen (U_cov c) := by
    intro c
    refine (hSubm.1 c).1.inter (isOpen_iUnion fun j => ?_)
    have hContφ : ContinuousOn (φ5 c j) (O5 c j) := (hAtlas5.2.2.2.1 c j).continuousOn
    exact hContφ.isOpen_inter_preimage (hAtlas5.2.1 c j).1 (hWNb.1 j).1
  have hK_sub : ∀ c, K_sky c ⊆ U_cov c := by
    intro c w hw
    refine ⟨(hK_comp c).2 hw, ?_⟩
    obtain ⟨⟨j, u⟩, hSame, huW⟩ := hWNb.2 (c, w) hw
    exact Set.mem_iUnion.mpr ⟨j, hSame.1, by change hitTransition F γ T R (Equiv.refl _) c j w ∈ W j; rwa [hSame.2]⟩
  -- Clean direct compactness argument using `atlasCoord φ5 (Q5 p.1 c.1 c.2 p.2) c`!
  have hEachChart : ∀ c : Bool × Bool, ∀ᶠ x in 𝓝 (0 : MPt),
      ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
        (skyBranch F γ T R x c q).1 ∈ U_cov c := by
    intro c
    let P_comp : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1
    have hPcomp : IsCompact P_comp := (isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)
    have hPoint : ∀ q ∈ P_comp, ∃ (A : Set MPt) (B : Set (ℂ × ℂ)),
        IsOpen A ∧ (0 : MPt) ∈ A ∧ IsOpen B ∧ q ∈ B ∧
        ∀ x ∈ A, ∀ q' ∈ B, ‖q'.1‖ ≤ 1 → ‖q'.2‖ ≤ 1 → (skyBranch F γ T R x c q').1 ∈ U_cov c := by
      intro q hq
      have hq1 : ‖q.1‖ ≤ 1 := mem_closedBall_zero_iff.mp hq.1
      have hq2 : ‖q.2‖ ≤ 1 := mem_closedBall_zero_iff.mp hq.2
      obtain ⟨j₀, hIn₀, hDiff₀⟩ := hHolQ_ab c.1 c.2 (0, q) ⟨mem_of_mem_nhds hWhol, Set.mem_univ _⟩
      have hAt0 : Q5 0 c.1 c.2 q = (c, ![0, 0, 0, q.1, q.2]) := by
        have hChart : skyChart c.1 c.2 q = c := by simp [skyChart, p1Normal, hq1, hq2]
        have hCoord : skyCoord c.1 c.2 q = q := by simp [skyCoord, p1Normal, hq1, hq2]
        have hBr := hCentVal h F γ ρ₀ R K T hHit c q (by linarith) (by linarith)
        change (skyChart c.1 c.2 q, (skyBranch F γ T R 0 (skyChart c.1 c.2 q) (skyCoord c.1 c.2 q)).1) = _
        rw [hChart, hCoord, hBr]
      have hInc_c : AtlasInChart O5 (Q5 0 c.1 c.2 q) c := by
        rw [hAt0]
        exact clc_atlasInChart_self hAtlas5 ((hSubm.1 c).2 ((hK_comp c).2 ⟨rfl, rfl, rfl, hq1, hq2⟩))
      have hj₀ : AtlasInChart O5 (Q5 0 c.1 c.2 q) j₀ := hIn₀.self_of_nhds
      have hMemO₀ : atlasCoord φ5 (Q5 0 c.1 c.2 q) j₀ ∈ O5 j₀ c := by
        have h1 := hAtlas5.2.2.2.2.1 _ _ hj₀
        have h2 := hAtlas5.2.2.2.2.2.1 _ _ _ hj₀
        exact (hAtlas5.2.2.2.2.2.2.1 j₀ _ c _ h1 (by rwa [h2])).1
      have hOpenO : O5 j₀ c ∈ 𝓝 (atlasCoord φ5 (Q5 0 c.1 c.2 q) j₀) :=
        (hAtlas5.2.1 j₀ c).1.mem_nhds hMemO₀
      have hCont_c : ContinuousAt (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 c.1 c.2 p.2) c) (0, q) := by
        have hφDiff : DifferentiableAt ℂ (φ5 j₀ c) (atlasCoord φ5 (Q5 0 c.1 c.2 q) j₀) :=
          (hAtlas5.2.2.2.1 j₀ c).differentiableAt hOpenO
        have hComp : DifferentiableAt ℂ
            (fun p : MPt × (ℂ × ℂ) => φ5 j₀ c (atlasCoord φ5 (Q5 p.1 c.1 c.2 p.2) j₀)) (0, q) :=
          hφDiff.comp (f := fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 c.1 c.2 p.2) j₀) (0, q) hDiff₀
        have hEqEv : (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 c.1 c.2 p.2) c) =ᶠ[𝓝 (0, q)]
            (fun p : MPt × (ℂ × ℂ) => φ5 j₀ c (atlasCoord φ5 (Q5 p.1 c.1 c.2 p.2) j₀)) := by
          filter_upwards [hIn₀, hDiff₀.continuousAt.eventually hOpenO] with p hpIn hpO
          exact (hAtlas5.2.2.2.2.2.2.1 _ j₀ c _ hpIn hpO).2.symm
        exact hComp.continuousAt.congr hEqEv.symm
      have hVal0 : atlasCoord φ5 (Q5 0 c.1 c.2 q) c ∈ U_cov c := by
        rw [hAt0]
        have hMemU : ![0, 0, 0, q.1, q.2] ∈ U5 c := (hSubm.1 c).2 ((hK_comp c).2 ⟨rfl, rfl, rfl, hq1, hq2⟩)
        change hitTransition F γ T R (Equiv.refl _) c c ![0, 0, 0, q.1, q.2] ∈ U_cov c
        rw [(hAtlas5.2.2.1 c).2 _ hMemU]
        exact hK_sub c ⟨rfl, rfl, rfl, hq1, hq2⟩
      have hEvMem : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (0, q),
          p.1 ∈ ball (0 : MPt) (R / 5) ∧ atlasCoord φ5 (Q5 p.1 c.1 c.2 p.2) c ∈ U_cov c := by
        have hB5 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (0, q), p.1 ∈ ball (0 : MPt) (R / 5) :=
          continuous_fst.continuousAt.eventually (ball_mem_nhds 0 (by linarith [hHit.1]))
        exact hB5.and (hCont_c.eventually ((hUcov_open c).mem_nhds hVal0))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hEvMem
      obtain ⟨P1, hP1, P2, hP2, hProd⟩ := hEvMem
      obtain ⟨A, hAsub, hAopen, hA0⟩ := _root_.mem_nhds_iff.mp hP1
      obtain ⟨B, hBsub, hBopen, hBq⟩ := _root_.mem_nhds_iff.mp hP2
      refine ⟨A, B, hAopen, hA0, hBopen, hBq, fun x hx q' hq' hq'1 hq'2 => ?_⟩
      have hres := hProd (hAsub hx) (hBsub hq')
      have hChart : skyChart c.1 c.2 q' = c := by simp [skyChart, p1Normal, hq'1, hq'2]
      have hCoord : skyCoord c.1 c.2 q' = q' := by simp [skyCoord, p1Normal, hq'1, hq'2]
      have hMemU := (hSkyConj h F γ ρ₀ R K T R T (Bool × Bool) (Equiv.refl _) hHit hHit.1 le_rfl hHit.2.1 le_rfl
        x (mem_ball_zero_iff.mp hres.1) c.1 c.2 q').1
      have hEq : atlasCoord φ5 (Q5 x c.1 c.2 q') c = (skyBranch F γ T R x c q').1 := by
        change φ5 (skyChart c.1 c.2 q') c (skyBranch F γ T R x (skyChart c.1 c.2 q') (skyCoord c.1 c.2 q')).1 = _
        rw [hChart, hCoord]
        exact (hAtlas5.2.2.1 c).2 _ (by simpa only [skyFamily, Equiv.refl_symm, Equiv.refl_apply, hChart, hCoord] using hMemU)
      rw [← hEq]
      exact hres.2
    choose Af Bf hAfOpen hAf0 hBfOpen hBfMem hAB using hPoint
    obtain ⟨F_fin, hFcov⟩ := hPcomp.elim_finite_subcover
      (fun q : P_comp => Bf q.1 q.2) (fun q => hBfOpen q.1 q.2)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hBfMem q hq⟩)
    let A_all : Set MPt := ⋂ q ∈ F_fin, Af q.1 q.2
    have hA_nhds : A_all ∈ 𝓝 (0 : MPt) := by
      rw [Filter.biInter_finset_mem]
      intro q _
      exact (hAfOpen q.1 q.2).mem_nhds (hAf0 q.1 q.2)
    filter_upwards [hA_nhds] with x hx q hq1 hq2
    have hqP : q ∈ P_comp := ⟨mem_closedBall_zero_iff.mpr hq1, mem_closedBall_zero_iff.mpr hq2⟩
    obtain ⟨q₀, hq₀F, hqB⟩ := Set.mem_iUnion₂.mp (hFcov hqP)
    have hxA : x ∈ Af q₀.1 q₀.2 := Set.mem_iInter₂.mp hx q₀ hq₀F
    exact hAB q₀.1 q₀.2 x hxA q hqB hq1 hq2
  filter_upwards [Filter.eventually_all.mpr hEachChart] with x hx a b z
  let c := skyChart a b z
  let q := skyCoord a b z
  have hq1 : ‖q.1‖ ≤ 1 := clc_p1Normal_norm_le_one a z.1
  have hq2 : ‖q.2‖ ≤ 1 := clc_p1Normal_norm_le_one b z.2
  have hMem := hx c q hq1 hq2
  refine ⟨hMem.1, ?_⟩
  obtain ⟨j, hO, hW⟩ := Set.mem_iUnion.mp hMem.2
  exact ⟨(j, φ5 c j (skyBranch F γ T R x c q).1), ⟨hO, rfl⟩, hW⟩
-- Curved conormal sky landing (projCotProj on ℓ x b z.2 and IsConormalToCurve) near 0!

private lemma clc_conormal_landing
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (R R₀ r R₀' : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hE : IsRadialFrameOn h ρ E)
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    (hFreeDet : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀' → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0)
    (r_s : ℝ) (hr_s : 0 < r_s)
    (hr_s2 : 11 * r_s < min ρ (min R (min R₀ (min R₀' (r / 3))))) :
    let Q'Plus := curvedConormalSky E H Γ
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      AtlasSame O3 φ3 (projCotProj (Q'Plus x a b z)) (ℓ x b z.2) ∧
      IsConormalToCurve φ3 (fun ζ => ℓ x b ζ) z.2 (Q'Plus x a b z) := by
  intro Q'Plus
  have hAtlas3 : IsHoloAtlas 3 U3 O3 φ3 := hQuot.2.2.1
  have hBall : ball (0 : MPt) r_s ∈ 𝓝 (0 : MPt) := ball_mem_nhds 0 hr_s
  filter_upwards [hBall] with x hx a b z
  have hx_lt : ‖x‖ < r_s := mem_ball_zero_iff.mp hx
  have hx_lp : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r :=
    (clc_toLp_norm_le_two_mul x).trans_lt (by
      have h11r : 11 * r_s < r / 3 := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      linarith)
  have h11ρ : 11 * r_s < ρ := hr_s2.trans_le (min_le_left _ _)
  have h11R₀ : 11 * r_s < R₀ := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h11R₀' : 11 * r_s < R₀' := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hE_det : (E x).det ≠ 0 := by
    have hOrth := (hE.2 x (mem_ball_zero_iff.mpr (by linarith))).2.1
    intro h0
    have hd := congrArg Matrix.det hOrth
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
    exact clc_metric_det_ne_zero hd.symm
  let p := p1Normal b z.2
  have hp_norm : ‖p.2‖ ≤ 1 := clc_p1Normal_norm_le_one b z.2
  have hP1Same : P1Same p.1 p.2 b z.2 := by
    unfold p p1Normal; split_ifs with h1
    · exact Or.inl ⟨rfl, rfl⟩
    · push Not at h1
      have hnz : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
      exact Or.inr ⟨Bool.not_ne_self b, inv_ne_zero hnz, (inv_inv z.2).symm⟩
  have hℓp := hQuot.2.2.2.2.2.2.2.2.2.2.1 x p.1 p.2 hx_lp (by linarith)
  have hSame_p_b : AtlasSame O3 φ3 (ℓ x p.1 p.2) (ℓ x b z.2) :=
    (hQuot.2.2.2.2.2.2.2.2.2.2.2.1 x hx_lp).1 p.1 p.2 b z.2 |>.mp hP1Same
  have hBaseSame : AtlasSame O3 φ3 (projCotProj (Q'Plus x a b z)) (ℓ x b z.2) := by
    have hProj : projCotProj (Q'Plus x a b z) = (p.1, H p.1 (x, p.2)) := by
      simp only [Q'Plus, curvedConormalSky, projCotProj]
      congr 1; ext m; fin_cases m <;> rfl
    rw [hProj]
    have hS1 : AtlasSame O3 φ3 (p.1, H p.1 (x, p.2)) (ℓ x p.1 p.2) :=
      hSymm hAtlas3 ⟨hℓp.2.1, hℓp.2.2⟩
    exact hTrans hAtlas3 hS1 hSame_p_b
  refine ⟨hBaseSame, ?_, ?_⟩
  · exact (hSymm hAtlas3 hBaseSame).2.symm
  · -- Conormal annihilation: ξ · deriv (ζ' ↦ atlasCoord φ3 (ℓ x b ζ') p.1) z.2 = 0
    let ξ := curvedConormalCovec E H Γ x a b z.1 z.2
    have hξ_dot : ∀ W : Point × ℂ,
        (∑ m : Fin 3, ξ m * fderiv ℂ (H p.1) (x, p.2) W m) =
          metricPair FixedTangent.metric
            (fun idx => p1Spinor a z.1 idx.1 * alphaPiUp p.1 p.2 idx.2) ((E x)⁻¹.mulVec W.1) := by
      intro W
      have hD0 := clc_conormalFrame_dot_fderiv_H h E R₀ r U3 O3 φ3 Ψ H Γ ℓ hQuot
        x p.1 p.2 0 hx_lp (by linarith) (mem_ball_zero_iff.mpr (by linarith)) hE_det
        (hFreeDet p.1 (x, p.2) (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith))) W
      have hD1 := clc_conormalFrame_dot_fderiv_H h E R₀ r U3 O3 φ3 Ψ H Γ ℓ hQuot
        x p.1 p.2 1 hx_lp (by linarith) (mem_ball_zero_iff.mpr (by linarith)) hE_det
        (hFreeDet p.1 (x, p.2) (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith))) W
      have hSum : (∑ m : Fin 3, ξ m * fderiv ℂ (H p.1) (x, p.2) W m) =
          p1Spinor a z.1 0 * (∑ m : Fin 3, curvedConormalFrameVec E H Γ x p.1 p.2 0 m * fderiv ℂ (H p.1) (x, p.2) W m) +
          p1Spinor a z.1 1 * (∑ m : Fin 3, curvedConormalFrameVec E H Γ x p.1 p.2 1 m * fderiv ℂ (H p.1) (x, p.2) W m) := by
        simp only [ξ, curvedConormalCovec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rfl
      rw [hSum, hD0, hD1]
      have hSplit : (fun idx : Index => p1Spinor a z.1 idx.1 * alphaPiUp p.1 p.2 idx.2) =
          p1Spinor a z.1 0 • (fun idx : Index => if idx.1 = 0 then alphaPiUp p.1 p.2 idx.2 else 0) +
          p1Spinor a z.1 1 • (fun idx : Index => if idx.1 = 1 then alphaPiUp p.1 p.2 idx.2 else 0) := by
        ext ⟨A, A'⟩; fin_cases A <;> simp
      rw [hSplit]
      simp only [metricPair, add_dotProduct, smul_dotProduct, smul_eq_mul]
    -- ξ ≠ 0 because p1Spinor a z.1 ⊗ alphaPiUp p.1 p.2 ≠ 0 and fderiv (H p.1) is surjective!
    have hξ_nz : ξ ≠ 0 := by
      intro h0
      have hAll : ∀ v : Point, metricPair FixedTangent.metric
          (fun idx => p1Spinor a z.1 idx.1 * alphaPiUp p.1 p.2 idx.2) ((E x)⁻¹.mulVec v) = 0 := by
        intro v
        have h1 := hξ_dot (v, 0)
        rw [h0] at h1
        simpa using h1.symm
      let u : Point := fun idx => p1Spinor a z.1 idx.1 * alphaPiUp p.1 p.2 idx.2
      have hu_nz : u ≠ 0 := by
        intro hu0
        let A₀ : SpinIndex := p1Hat a
        let A'₀ : SpinIndex := if p.1 then 0 else 1
        have h1 : p1Spinor a z.1 A₀ = 1 := by simp [A₀, p1Spinor]
        have h2 : alphaPiUp p.1 p.2 A'₀ ≠ 0 := by
          cases hp1 : p.1 <;> simp [A'₀, hp1, alphaPiUp, alphaPiLow, FixedTangent.epsilonUpper,
            FixedTangent.epsilonLower, Fin.sum_univ_two]
        have h3 := congrFun hu0 (A₀, A'₀)
        simp only [u, h1, one_mul, Pi.zero_apply] at h3
        exact h2 h3
      obtain ⟨q, hq⟩ : ∃ q : Index, u q ≠ 0 := by
        by_contra hall; push Not at hall; exact hu_nz (funext hall)
      have hTest := hAll ((E x).mulVec (FixedTangent.metric.mulVec (Pi.single q 1)))
      have hInvE : (E x)⁻¹ * E x = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE_det)
      rw [Matrix.mulVec_mulVec, hInvE, Matrix.one_mulVec] at hTest
      simp only [metricPair, Matrix.mulVec_mulVec, FixedTangent.metric_mul_self, Matrix.one_mulVec,
        dotProduct_single, mul_one] at hTest
      exact hq hTest
    have hFNZ : ξ (firstNonzeroFin3 ξ) ≠ 0 := clc_firstNonzeroFin3_ne_zero hξ_nz
    let l := firstNonzeroFin3 ξ
    have hCov : cotCovector l (cotSlope (Q'Plus x a b z).2) = (ξ l)⁻¹ • ξ := by
      have hS : cotSlope (Q'Plus x a b z).2 = ![ξ (cotIdx1 l) / ξ l, ξ (cotIdx2 l) / ξ l] := by
        ext m; fin_cases m <;> rfl
      rw [hS]
      exact clc_cotCovector_normalized l ξ hFNZ
    -- Compute deriv (ζ' ↦ atlasCoord φ3 (ℓ x b ζ') p.1) z.2 as scalar multiple of fderiv (H p.1) (x, p.2) (0, 1)
    have hCurveVel : ∃ c_vel : ℂ, ∀ m : Fin 3,
        deriv (fun ζ' => atlasCoord φ3 (ℓ x b ζ') p.1 m) z.2 =
          c_vel * fderiv ℂ (H p.1) (x, p.2) (0, 1) m := by
      rcases hQuot.2.2.2.2.2.2.1 with ⟨rH, hrH_gt, _, hH_props⟩
      have hHDiff : DifferentiableAt ℂ (H p.1) (x, p.2) :=
        ((hH_props p.1).1 (x, p.2) ⟨mem_ball_zero_iff.mpr (by
          have hxn : ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
            rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            intro idx; exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) idx
          linarith), mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt
      by_cases hnorm : ‖z.2‖ ≤ 1
      · have hp_eq : p = (b, z.2) := by simp [p, p1Normal, hnorm]
        have hEqEv : ∀ᶠ ζ' in 𝓝 z.2, atlasCoord φ3 (ℓ x b ζ') p.1 = H p.1 (x, ζ') := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
            (by change ‖z.2‖ < 4 / 3; linarith)] with ζ' hζ'
          rw [hp_eq]
          exact (hQuot.2.2.2.2.2.2.2.2.2.2.1 x b ζ' hx_lp hζ').2.2
        refine ⟨1, fun m => ?_⟩
        have hd : HasDerivAt (fun ζ' => H p.1 (x, ζ') m) (fderiv ℂ (H p.1) (x, p.2) (0, 1) m) z.2 := by
          have hHD : HasFDerivAt (H p.1) (fderiv ℂ (H p.1) (x, p.2)) (x, z.2) := by
            have hp2 : p.2 = z.2 := congrArg Prod.snd hp_eq
            rw [← hp2]; exact hHDiff.hasFDerivAt
          exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) m).hasFDerivAt.comp (x, z.2)
            hHD).comp_hasDerivAt z.2 (clc_hasDerivAt_prodMk (hasDerivAt_const z.2 x) (hasDerivAt_id' z.2))
        rw [one_mul, (hd.congr_of_eventuallyEq (hEqEv.mono fun ζ' h => congrFun h m)).deriv]
      · push Not at hnorm
        have hnz : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
        have hp_eq : p = (!b, z.2⁻¹) := by simp [p, p1Normal, not_le.mpr hnorm]
        have hEqEv : ∀ᶠ ζ' in 𝓝 z.2, atlasCoord φ3 (ℓ x b ζ') p.1 = H p.1 (x, ζ'⁻¹) := by
          have h1 : ∀ᶠ ζ' in 𝓝 z.2, ζ' ≠ 0 := isOpen_ne.mem_nhds hnz
          have h2 : ∀ᶠ ζ' in 𝓝 z.2, ‖ζ'⁻¹‖ < 4 / 3 :=
            (continuousAt_inv₀ hnz).norm.eventually (Iio_mem_nhds (by dsimp only; rw [norm_inv]; have : ‖z.2‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hnorm; linarith))
          filter_upwards [h1, h2] with ζ' hζ'nz hζ'inv
          have hP1 : P1Same b ζ' (!b) ζ'⁻¹ := Or.inr ⟨(Bool.not_ne_self b).symm, hζ'nz, rfl⟩
          have hS := (hQuot.2.2.2.2.2.2.2.2.2.2.2.1 x hx_lp).1 b ζ' (!b) ζ'⁻¹ |>.mp hP1
          have hℓ' := hQuot.2.2.2.2.2.2.2.2.2.2.1 x (!b) ζ'⁻¹ hx_lp hζ'inv
          have hS2 : AtlasSame O3 φ3 (ℓ x (!b) ζ'⁻¹) (!b, H (!b) (x, ζ'⁻¹)) := ⟨hℓ'.2.1, hℓ'.2.2⟩
          have hT := hTrans hAtlas3 hS hS2
          rw [hp_eq]
          exact hT.2
        refine ⟨-(z.2 ^ 2)⁻¹, fun m => ?_⟩
        have hInvD : HasDerivAt (fun ζ' : ℂ => ζ'⁻¹) (-(z.2 ^ 2)⁻¹) z.2 := hasDerivAt_inv hnz
        have hd : HasDerivAt (fun ζ' => H p.1 (x, ζ'⁻¹) m)
            ((-(z.2 ^ 2)⁻¹) * fderiv ℂ (H p.1) (x, p.2) (0, 1) m) z.2 := by
          have hHD : HasFDerivAt (H p.1) (fderiv ℂ (H p.1) (x, p.2)) (x, z.2⁻¹) := by
            have hp2 : p.2 = z.2⁻¹ := congrArg Prod.snd hp_eq
            rw [← hp2]; exact hHDiff.hasFDerivAt
          have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) m).hasFDerivAt.comp (x, z.2⁻¹)
            hHD).comp_hasDerivAt z.2 (clc_hasDerivAt_prodMk (hasDerivAt_const z.2 x) hInvD)
          have h2 : fderiv ℂ (H p.1) (x, p.2) (0, -(z.2 ^ 2)⁻¹) = (-(z.2 ^ 2)⁻¹) • fderiv ℂ (H p.1) (x, p.2) (0, 1) := by
            rw [← map_smul]; congr 1; ext <;> simp
          refine h1.congr_deriv ?_
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            h2, Pi.smul_apply, smul_eq_mul]
        exact (hd.congr_of_eventuallyEq (hEqEv.mono fun ζ' h => congrFun h m)).deriv
    obtain ⟨c_vel, hVel⟩ := hCurveVel
    change (∑ m : Fin 3, cotCovector l (cotSlope (Q'Plus x a b z).2) m *
      deriv (fun ζ' => atlasCoord φ3 (ℓ x b ζ') p.1 m) z.2) = 0
    rw [hCov]
    simp_rw [Pi.smul_apply, smul_eq_mul, hVel]
    have hFact : (∑ m : Fin 3, (ξ l)⁻¹ * ξ m * (c_vel * fderiv ℂ (H p.1) (x, p.2) (0, 1) m)) =
        (ξ l)⁻¹ * c_vel * (∑ m : Fin 3, ξ m * fderiv ℂ (H p.1) (x, p.2) (0, 1) m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hFact, hξ_dot (0, 1)]
    simp [metricPair]

private lemma clc_sky_map_eq
    (hSubmCore : T_8_2_curved_alpha_submersion_core_v1)
    (hSkyKod : T_4_2_sky_kodaira)
    (hSkyConj : T_4_2_sky_canonical_conj)
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T R₀ r R₀' : ℝ)
    (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
    (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (W : (Bool × Bool) → Set (Fin 5 → ℂ))
    (hE : IsRadialFrameOn h ρ E)
    (hHit : IsHitFlowData h F γ ρ₀ R K T)
    (hEF : ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x)
    (hTrans5 : IsHitTransition F γ T R (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)))
    (hRayObj : IsRayObjectT Λ (canonicalRayTuple Λ h F γ P R T))
    (hQuot : IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ)
    (hConnAna : ∀ x ∈ ball (0 : Point) ρ, ∀ m : Index,
      (∀ i j, AnalyticAt ℂ (fun y => frameConnMatrix h E y m i j) x) ∧
      SpinConnectionAlgebra.EtaSkew (frameConnMatrix h E x m))
    (hFreeDet : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀' → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0)
    (r_s : ℝ) (hr_s : 0 < r_s) (hr_s1 : r_s ≤ 1 / 100)
    (hr_s2 : 11 * r_s < min ρ (min R (min R₀ (min R₀' (r / 3)))))
    (hr_sT : 3 * r_s < T) (hr_sR : r_s ≤ R)
    (hConnSmall : ∀ y ∈ ball (0 : Point) (11 * r_s), ∀ m i j : Index,
      ‖frameConnMatrix h E y m i j‖ ≤ 1 / 1000)
    (hSubm : IsAlphaSubmersion (fun i => canonChart R i)
      (fun i j => hitOverlap F γ T R i j) (hitTransition F γ T R (Equiv.refl _))
      (hilbertForm h F (Equiv.refl _)) U3 O3 φ3
      (fun i => {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4})
      (curvedAlphaSubmersion (Equiv.refl _) H))
    (hCot1 : IsHoloAtlas 5 (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3))
    (hCot2_1 : ∀ (i : Bool × Bool) (y : Fin 5 → ℂ) (j : Bool),
      y ∈ {w : Fin 5 → ℂ | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4} →
      AtlasInChart O3 (curvedAlphaSubmersion (Equiv.refl _) H (i, y)) j →
      let ξ := annihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) i y j
      ξ ≠ 0 ∧ IsAnnihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) i y j ξ ∧
      ∀ ξ' : Fin 3 → ℂ, IsAnnihilatorCovector (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) i y j ξ' → ξ' = ξ)
    (hCot2_wd : ∀ p₁ p₂, p₁.2 ∈ {w : Fin 5 → ℂ | ‖hitBase p₁.1 w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4} →
      p₂.2 ∈ {w : Fin 5 → ℂ | ‖hitBase p₂.1 w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4} →
      AtlasSame (fun i j => hitOverlap F γ T R i j) (hitTransition F γ T R (Equiv.refl _)) p₁ p₂ →
      AtlasSame (projCotO O3 φ3) (projCotPhi φ3)
        (annihilatorMap (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) p₁)
        (annihilatorMap (hilbertForm h F (Equiv.refl _)) φ3 (curvedAlphaSubmersion (Equiv.refl _) H) p₂))
    (hWsub : ∀ i, W i ⊆ {w : Fin 5 → ℂ | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4})
    (hSkyInW : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      (skyFamily F γ T R (Equiv.refl _) x a b z).2 ∈
        {w : Fin 5 → ℂ | ‖hitBase (skyFamily F γ T R (Equiv.refl _) x a b z).1 w‖ < r_s ∧
          ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4} ∧
      AtlasIn (fun i j => hitOverlap F γ T R i j) (hitTransition F γ T R (Equiv.refl _)) W
        (skyFamily F γ T R (Equiv.refl _) x a b z)) :
    let e := Equiv.refl (Bool × Bool)
    let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
    let φ5 := hitTransition F γ T R e
    let α5 := hilbertForm h F e
    let Q5 := skyFamily F γ T R e
    let ρPlus := curvedAlphaSubmersion e H
    let CPlus := annihilatorMap α5 φ3 ρPlus
    let Q'Plus := curvedConormalSky E H Γ
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      AtlasMapsTo O5 φ5 (projCotO O3 φ3) (projCotPhi φ3) W CPlus
        (Q5 x a b z) (Q'Plus x a (!b) (z.1, -z.2)) := by
  intro e O5 φ5 α5 Q5 ρPlus CPlus Q'Plus
  let U5 := fun i => canonChart R (e i)
  let V_sub : (Bool × Bool) → Set (Fin 5 → ℂ) :=
    fun i => {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
  have hAtlas5 : IsHoloAtlas 5 U5 O5 φ5 := hRayObj.1.1.1
  have hAtlas3 : IsHoloAtlas 3 U3 O3 φ3 := hQuot.2.2.1
  have hBall : ball (0 : MPt) (min r_s (R / 5)) ∈ 𝓝 (0 : MPt) :=
    ball_mem_nhds 0 (lt_min hr_s (by linarith [hHit.1]))
  rcases hRayObj.1.1.2.2.1 with ⟨W_hol, hWhol, hHolQ⟩
  filter_upwards [hBall, hSkyInW, hSkyInW.eventually_nhds, hWhol, hRayObj.1.1.2.2.2] with
      x hxBall hxW hxW_ev hxWhol hxSkyAt a b z
  have hx_lt : ‖x‖ < r_s := (mem_ball_zero_iff.mp hxBall).trans_le (min_le_left _ _)
  have hx_R5 : ‖x‖ < R / 5 := (mem_ball_zero_iff.mp hxBall).trans_le (min_le_right _ _)
  have h11ρ : 11 * r_s < ρ := hr_s2.trans_le (min_le_left _ _)
  have h11R₀ : 11 * r_s < R₀ := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h11R₀' : 11 * r_s < R₀' := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h11r : 11 * r_s < r / 3 := hr_s2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hx_lp : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r :=
    (clc_toLp_norm_le_two_mul x).trans_lt (by linarith)
  have hE_det : (E x).det ≠ 0 := by
    have hOrth := (hE.2 x (mem_ball_zero_iff.mpr (by linarith))).2.1
    intro h0
    have hd := congrArg Matrix.det hOrth
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
    exact clc_metric_det_ne_zero hd.symm
  let c := skyChart a b z
  let q := skyCoord a b z
  let w := (Q5 x a b z).2
  have hwV : w ∈ V_sub c := (hxW a b z).1
  have hq1 : ‖q.1‖ ≤ 1 := clc_p1Normal_norm_le_one a z.1
  have hq2 : ‖q.2‖ ≤ 1 := clc_p1Normal_norm_le_one b z.2
  have hP_eq : p1Normal (!b) (-z.2) = (!c.2, -q.2) := clc_p1Normal_neg_not b z.2
  -- Helper: geodesic H-constancy on any sky point Q5 x' a' b' z' in V_sub with ‖x'‖ < min r_s (R/5)
  have hSky_H_eq : ∀ (x' : MPt) (a' b' : Bool) (z' : ℂ × ℂ),
      ‖x'‖ < r_s → ‖x'‖ < R / 5 →
      (Q5 x' a' b' z').2 ∈ V_sub (Q5 x' a' b' z').1 →
      H (!(skyChart a' b' z').2) (hitBase (skyChart a' b' z') (Q5 x' a' b' z').2, -(Q5 x' a' b' z').2 4) =
        H (!(skyChart a' b' z').2) (x', -(skyCoord a' b' z').2) := by
    intro x' a' b' z' hx'r hx'R5 hw'V
    let c' := skyChart a' b' z'
    let q' := skyCoord a' b' z'
    have hq'1 : ‖q'.1‖ ≤ 1 := clc_p1Normal_norm_le_one a' z'.1
    have hq'2 : ‖q'.2‖ ≤ 1 := clc_p1Normal_norm_le_one b' z'.2
    obtain ⟨_, s_hit, τ, hsNZ, hHitAt⟩ :=
      hSkyConj h F γ ρ₀ R K T R T (Bool × Bool) e hHit hHit.1 le_rfl hHit.2.1 le_rfl x' hx'R5 a' b' z'
    have hRes := hSubmCore.2.1 h ρ E F γ ρ₀ R K T R₀ r R₀' U3 O3 φ3 Ψ H Γ ℓ
      hE hHit hEF hQuot hConnAna hFreeDet r_s hr_s hr_s1 hr_s2 hr_sT hConnSmall
      (c := c') (d := c') (x₀ := x') (x₁ := hitBase c' (Q5 x' a' b' z').2)
      (z := q') (w := ((Q5 x' a' b' z').2 3, (Q5 x' a' b' z').2 4))
      hx'r hw'V.1 (by linarith) (by linarith) hw'V.2.1 hw'V.2.2 hsNZ hHitAt.1 hHitAt.2.1 hHitAt.2.2
    exact (hRes.2 rfl).symm
  have hIn3_c : AtlasInChart O3 (ρPlus (c, w)) (!c.2) :=
    clc_atlasInChart_self hAtlas3 (hSubm.2.1 c w hwV)
  have hRho_w_eq : H (!c.2) (hitBase c w, -w 4) = H (!c.2) (x, -q.2) :=
    hSky_H_eq x a b z hx_lt hx_R5 hwV
  let ξ_ann : Fin 3 → ℂ := annihilatorCovector α5 φ3 ρPlus c w (!c.2)
  let ξ_con : Fin 3 → ℂ := curvedConormalCovec E H Γ x a (!b) z.1 (-z.2)
  have hξ_ann_spec := hCot2_1 c w (!c.2) hwV hIn3_c
  have hξ_ann_nz : ξ_ann ≠ 0 := hξ_ann_spec.1
  -- Helper: dot product of ξ_con with fderiv (H (!c.2)) (x, -q.2) W
  have hξ_con_dot : ∀ W : Point × ℂ,
      (∑ m : Fin 3, ξ_con m * fderiv ℂ (H (!c.2)) (x, -q.2) W m) =
        metricPair FixedTangent.metric
          (fun idx => p1Spinor a z.1 idx.1 * alphaPiUp (!c.2) (-q.2) idx.2) ((E x)⁻¹.mulVec W.1) := by
    intro W
    have hD0 := clc_conormalFrame_dot_fderiv_H h E R₀ r U3 O3 φ3 Ψ H Γ ℓ hQuot
      x (!c.2) (-q.2) 0 hx_lp (by rw [norm_neg]; linarith) (mem_ball_zero_iff.mpr (by linarith)) hE_det
      (hFreeDet (!c.2) (x, -q.2) (mem_ball_zero_iff.mpr (by linarith))
        (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))) W
    have hD1 := clc_conormalFrame_dot_fderiv_H h E R₀ r U3 O3 φ3 Ψ H Γ ℓ hQuot
      x (!c.2) (-q.2) 1 hx_lp (by rw [norm_neg]; linarith) (mem_ball_zero_iff.mpr (by linarith)) hE_det
      (hFreeDet (!c.2) (x, -q.2) (mem_ball_zero_iff.mpr (by linarith))
        (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))) W
    have hSum : (∑ m : Fin 3, ξ_con m * fderiv ℂ (H (!c.2)) (x, -q.2) W m) =
        p1Spinor a z.1 0 * (∑ m : Fin 3, curvedConormalFrameVec E H Γ x (!c.2) (-q.2) 0 m *
          fderiv ℂ (H (!c.2)) (x, -q.2) W m) +
        p1Spinor a z.1 1 * (∑ m : Fin 3, curvedConormalFrameVec E H Γ x (!c.2) (-q.2) 1 m *
          fderiv ℂ (H (!c.2)) (x, -q.2) W m) := by
      simp only [ξ_con, curvedConormalCovec, hP_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hSum, hD0, hD1]
    have hSplit : (fun idx : Index => p1Spinor a z.1 idx.1 * alphaPiUp (!c.2) (-q.2) idx.2) =
        p1Spinor a z.1 0 • (fun idx : Index => if idx.1 = 0 then alphaPiUp (!c.2) (-q.2) idx.2 else 0) +
        p1Spinor a z.1 1 • (fun idx : Index => if idx.1 = 1 then alphaPiUp (!c.2) (-q.2) idx.2 else 0) := by
      ext ⟨A, A'⟩; fin_cases A <;> simp
    rw [hSplit]
    simp only [metricPair, add_dotProduct, smul_dotProduct, smul_eq_mul]
  -- Helper: atlas-holomorphic coordinate of Q5 in chart c around (x, z')
  have hQ5_chart_hol : ∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O5 (Q5 x a' b' z') c →
      (∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z'), AtlasInChart O5 (Q5 p.1 a' b' p.2) c) ∧
      DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) c) (x, z') := by
    intro a' b' z' hj
    obtain ⟨j₀, hIn₀, hDiff₀⟩ := hHolQ a' b' (x, z') ⟨hxWhol, Set.mem_univ _⟩
    have hj₀ : AtlasInChart O5 (Q5 x a' b' z') j₀ := hIn₀.self_of_nhds
    have hMemO₀ : atlasCoord φ5 (Q5 x a' b' z') j₀ ∈ O5 j₀ c := by
      have h1 := hAtlas5.2.2.2.2.1 _ _ hj₀
      have h2 := hAtlas5.2.2.2.2.2.1 _ _ _ hj₀
      exact (hAtlas5.2.2.2.2.2.2.1 j₀ _ c _ h1 (by rwa [h2])).1
    have hOpenO : O5 j₀ c ∈ 𝓝 (atlasCoord φ5 (Q5 x a' b' z') j₀) :=
      (hAtlas5.2.1 j₀ c).1.mem_nhds hMemO₀
    have hMemO : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z'), atlasCoord φ5 (Q5 p.1 a' b' p.2) j₀ ∈ O5 j₀ c :=
      hDiff₀.continuousAt.eventually hOpenO
    refine ⟨?_, ?_⟩
    · filter_upwards [hIn₀, hMemO] with p hpIn hpO
      exact (hAtlas5.2.2.2.2.2.2.1 _ j₀ c _ hpIn hpO).1
    · have hEqEv : (fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) c) =ᶠ[𝓝 (x, z')]
          (fun p : MPt × (ℂ × ℂ) => φ5 j₀ c (atlasCoord φ5 (Q5 p.1 a' b' p.2) j₀)) := by
        filter_upwards [hIn₀, hMemO] with p hpIn hpO
        exact (hAtlas5.2.2.2.2.2.2.1 _ j₀ c _ hpIn hpO).2.symm
      have hφDiff : DifferentiableAt ℂ (φ5 j₀ c) (atlasCoord φ5 (Q5 x a' b' z') j₀) :=
        (hAtlas5.2.2.2.1 j₀ c).differentiableAt hOpenO
      have hComp : DifferentiableAt ℂ
          (fun p : MPt × (ℂ × ℂ) => φ5 j₀ c (atlasCoord φ5 (Q5 p.1 a' b' p.2) j₀)) (x, z') :=
        hφDiff.comp (f := fun p : MPt × (ℂ × ℂ) => atlasCoord φ5 (Q5 p.1 a' b' p.2) j₀) (x, z') hDiff₀
      exact hComp.congr_of_eventuallyEq hEqEv
  -- Differentiability of w' ↦ atlasCoord φ3 (ρPlus (c, w')) (!c.2) at w
  have hRho_diff_w : DifferentiableAt ℂ (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2)) w := by
    obtain ⟨j₀, hIn₀, hDiff₀⟩ := hSubm.2.2.1.2 (c, w) hwV
    have hj₀ : AtlasInChart O3 (ρPlus (c, w)) j₀ := hIn₀.self_of_nhds
    have hMemO₀ : atlasCoord φ3 (ρPlus (c, w)) j₀ ∈ O3 j₀ (!c.2) := by
      have h1 := hAtlas3.2.2.2.2.1 _ _ hj₀
      have h2 := hAtlas3.2.2.2.2.2.1 _ _ _ hj₀
      exact (hAtlas3.2.2.2.2.2.2.1 j₀ _ (!c.2) _ h1 (by rwa [h2])).1
    have hOpenO : O3 j₀ (!c.2) ∈ 𝓝 (atlasCoord φ3 (ρPlus (c, w)) j₀) :=
      (hAtlas3.2.1 j₀ (!c.2)).1.mem_nhds hMemO₀
    have hEqEv : (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2)) =ᶠ[𝓝 w]
        (fun w' => φ3 j₀ (!c.2) (atlasCoord φ3 (ρPlus (c, w')) j₀)) := by
      filter_upwards [hIn₀, hDiff₀.continuousAt.eventually hOpenO] with w' hw'In hw'O
      exact (hAtlas3.2.2.2.2.2.2.1 _ j₀ (!c.2) _ hw'In hw'O).2.symm
    have hφDiff : DifferentiableAt ℂ (φ3 j₀ (!c.2)) (atlasCoord φ3 (ρPlus (c, w)) j₀) :=
      (hAtlas3.2.2.2.1 j₀ (!c.2)).differentiableAt hOpenO
    exact (hφDiff.comp (f := fun w' => atlasCoord φ3 (ρPlus (c, w')) j₀) w hDiff₀).congr_of_eventuallyEq hEqEv
  -- Differentiability of H (!c.2) at (x, -q.2)
  rcases hQuot.2.2.2.2.2.2.1 with ⟨rH, hrH_gt, _, hH_props⟩
  have hHDiff_xq : DifferentiableAt ℂ (H (!c.2)) (x, -q.2) :=
    ((hH_props (!c.2)).1 (x, -q.2) ⟨mem_ball_zero_iff.mpr (by linarith),
      mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith)⟩).differentiableAt
  -- Scalar proportionality factor t_sc
  let s_b : ℂ := if ‖z.2‖ ≤ 1 then 1 else z.2
  let t_sc : ℂ := skyTwist F γ T R e φ5 x a b z c * (s_b * (if c.2 then (1 : ℂ) else -1))
  -- Step A: Variation in x' ∈ MPt gives (ξ_ann - t_sc • ξ_con) · dH(v, 0) = 0 for all v : MPt!
  have hEq_v : ∀ v : MPt,
      ∑ m : Fin 3, (ξ_ann m - t_sc * ξ_con m) * fderiv ℂ (H (!c.2)) (x, -q.2) (v, 0) m = 0 := by
    intro v
    have hIn_c : AtlasInChart O5 (Q5 x a b z) c :=
      clc_atlasInChart_self hAtlas5 ((hSubm.1 c).2 hwV)
    have hDx_Q : DifferentiableAt ℂ (fun x' => atlasCoord φ5 (Q5 x' a b z) c) x :=
      (hQ5_chart_hol a b z hIn_c).2.comp (f := fun x' : MPt => (x', z)) x
        (differentiableAt_id.prodMk (differentiableAt_const z))
    have hAt_x : atlasCoord φ5 (Q5 x a b z) c = w :=
      (hAtlas5.2.2.1 c).2 w ((hSubm.1 c).2 hwV)
    have hEqEv_x :
        (fun x' => atlasCoord φ3 (ρPlus (c, atlasCoord φ5 (Q5 x' a b z) c)) (!c.2)) =ᶠ[𝓝 x]
        (fun x' => H (!c.2) (x', -q.2)) := by
      filter_upwards [isOpen_ball.mem_nhds hxBall, hxW_ev] with x' hx'B hx'W
      have hx'lt : ‖x'‖ < r_s := (mem_ball_zero_iff.mp hx'B).trans_le (min_le_left _ _)
      have hx'R5 : ‖x'‖ < R / 5 := (mem_ball_zero_iff.mp hx'B).trans_le (min_le_right _ _)
      have hw'V : (Q5 x' a b z).2 ∈ V_sub c := (hx'W a b z).1
      have hCoord5 : atlasCoord φ5 (Q5 x' a b z) c = (Q5 x' a b z).2 :=
        (hAtlas5.2.2.1 c).2 _ ((hSubm.1 c).2 hw'V)
      rw [hCoord5]
      have hCoord3 : atlasCoord φ3 (ρPlus (c, (Q5 x' a b z).2)) (!c.2) =
          H (!c.2) (hitBase c (Q5 x' a b z).2, -(Q5 x' a b z).2 4) :=
        (hAtlas3.2.2.1 (!c.2)).2 _ (hSubm.2.1 c _ hw'V)
      rw [hCoord3]
      exact hSky_H_eq x' a b z hx'lt hx'R5 hw'V
    have hD_lhs : HasFDerivAt
        (fun x' => atlasCoord φ3 (ρPlus (c, atlasCoord φ5 (Q5 x' a b z) c)) (!c.2))
        ((fderiv ℂ (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2)) w).comp
          (fderiv ℂ (fun x' => atlasCoord φ5 (Q5 x' a b z) c) x)) x := by
      have h1 : HasFDerivAt (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2))
          (fderiv ℂ (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2)) w) (atlasCoord φ5 (Q5 x a b z) c) := by
        rw [hAt_x]; exact hRho_diff_w.hasFDerivAt
      exact h1.comp (f := fun x' => atlasCoord φ5 (Q5 x' a b z) c) x hDx_Q.hasFDerivAt
    have hD_rhs : HasFDerivAt (fun x' => H (!c.2) (x', -q.2))
        ((fderiv ℂ (H (!c.2)) (x, -q.2)).comp (ContinuousLinearMap.inl ℂ MPt ℂ)) x :=
      hHDiff_xq.hasFDerivAt.comp (f := fun x' : MPt => (x', -q.2)) x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (-q.2) x))
    have hD_eq := (hD_lhs.congr_of_eventuallyEq hEqEv_x.symm).unique hD_rhs
    have hPush : fderiv ℂ (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2)) w
        (fderiv ℂ (fun x' => atlasCoord φ5 (Q5 x' a b z) c) x v) =
        fderiv ℂ (H (!c.2)) (x, -q.2) (v, 0) :=
      congrArg (fun L : MPt →L[ℂ] (Fin 3 → ℂ) => L v) hD_eq
    have hAnnEval := hξ_ann_spec.2.1 (fderiv ℂ (fun x' => atlasCoord φ5 (Q5 x' a b z) c) x v)
    rw [hPush] at hAnnEval
    have hKod := hSkyKod h F γ ρ₀ R K T R T (Bool × Bool) e φ5 hHit hHit.1 le_rfl hHit.2.1 le_rfl
      hTrans5 x hx_R5 v a b z c hIn_c
    have hRHS_eq : α5 c w (fderiv ℂ (fun x' => atlasCoord φ5 (Q5 x' a b z) c) x v) =
        t_sc * (∑ m : Fin 3, ξ_con m * fderiv ℂ (H (!c.2)) (x, -q.2) (v, 0) m) := by
      have h1 : α5 c w (fderiv ℂ (fun x' => atlasCoord φ5 (Q5 x' a b z) c) x v) =
          skyKod φ5 α5 Q5 x v a b z c := by
        unfold skyKod; rw [hAt_x]
      rw [h1, hKod, hξ_con_dot (v, 0)]
      have hxMin : x ∈ ball (0 : Point) (min ρ R) :=
        mem_ball_zero_iff.mpr (lt_min (by linarith) (hx_lt.trans_le hr_sR))
      have hNullRel : nullDir (a, b) z =
          (s_b * (if c.2 then (1 : ℂ) else -1)) •
            (fun idx : Index => p1Spinor a z.1 idx.1 * alphaPiUp (!c.2) (-q.2) idx.2) := by
        ext ⟨A, A'⟩
        simp only [nullDir, Pi.smul_apply, smul_eq_mul]
        have hPiRel : p1Spinor b z.2 A' = s_b * p1Spinor c.2 q.2 A' := by
          by_cases hnorm : ‖z.2‖ ≤ 1
          · have hc2 : c.2 = b := by simp [c, skyChart, p1Normal, hnorm]
            have hq2' : q.2 = z.2 := by simp [q, skyCoord, p1Normal, hnorm]
            simp [s_b, hnorm, hc2, hq2']
          · have hnz : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
            have hc2 : c.2 = !b := by simp [c, skyChart, p1Normal, hnorm]
            have hq2' : q.2 = z.2⁻¹ := by simp [q, skyCoord, p1Normal, hnorm]
            simp only [s_b, hnorm, ↓reduceIte, hc2, hq2']
            cases b <;> fin_cases A' <;> simp [p1Spinor, p1Hat, mul_inv_cancel₀ hnz]
        rw [hPiRel, clc_p1Spinor_eq_alphaPiUp c.2 q.2 A']
        ring
      have hOrth := (hE.2 x (mem_ball_zero_iff.mpr (by linarith))).2.1
      have hInvE : E x * (E x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE_det)
      have hMetPull : ∀ u : Point, metricPair (h x) ((E x).mulVec u) v =
          metricPair FixedTangent.metric u ((E x)⁻¹.mulVec v) := by
        intro u
        have hvE : v = (E x).mulVec ((E x)⁻¹.mulVec v) := by
          rw [Matrix.mulVec_mulVec, hInvE, Matrix.one_mulVec]
        conv_lhs => rw [hvE]
        exact clc_metricPair_orth (h x) (E x) hOrth u ((E x)⁻¹.mulVec v)
      rw [← hEF x hxMin, hNullRel, Matrix.mulVec_smul]
      have hScalePair : metricPair (h x)
          ((s_b * (if c.2 then (1 : ℂ) else -1)) •
            (E x).mulVec (fun idx : Index => p1Spinor a z.1 idx.1 * alphaPiUp (!c.2) (-q.2) idx.2)) v =
          (s_b * (if c.2 then (1 : ℂ) else -1)) *
            metricPair (h x)
              ((E x).mulVec (fun idx : Index => p1Spinor a z.1 idx.1 * alphaPiUp (!c.2) (-q.2) idx.2)) v := by
        simp only [metricPair, smul_dotProduct, smul_eq_mul]
      rw [hScalePair, hMetPull]
      simp only [t_sc]
      ring
    have hEq1 : (∑ m : Fin 3, ξ_ann m * fderiv ℂ (H (!c.2)) (x, -q.2) (v, 0) m) =
        t_sc * (∑ m : Fin 3, ξ_con m * fderiv ℂ (H (!c.2)) (x, -q.2) (v, 0) m) :=
      hAnnEval.trans hRHS_eq
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    exact sub_eq_zero.mpr hEq1
  -- Step B: Variation in ζ' around q.2 gives (ξ_ann - t_sc • ξ_con) · dH(0, -1) = 0!
  have hEq_zeta :
      ∑ m : Fin 3, (ξ_ann m - t_sc * ξ_con m) * fderiv ℂ (H (!c.2)) (x, -q.2) (0, -1) m = 0 := by
    have hQ5_cq : Q5 x c.1 c.2 q = (c, w) := by
      have hCh : skyChart c.1 c.2 q = c := by simp [skyChart, p1Normal, hq1, hq2]
      have hCo : skyCoord c.1 c.2 q = q := by simp [skyCoord, p1Normal, hq1, hq2]
      change (skyChart c.1 c.2 q, (skyBranch F γ T R x (skyChart c.1 c.2 q) (skyCoord c.1 c.2 q)).1) = _
      rw [hCh, hCo]; rfl
    have hIn_c_q : AtlasInChart O5 (Q5 x c.1 c.2 q) c := by
      rw [hQ5_cq]; exact clc_atlasInChart_self hAtlas5 ((hSubm.1 c).2 hwV)
    have hAt_q : atlasCoord φ5 (Q5 x c.1 c.2 q) c = w := by
      rw [hQ5_cq]; exact (hAtlas5.2.2.1 c).2 w ((hSubm.1 c).2 hwV)
    obtain ⟨hIn_z, hDiff_z⟩ := hQ5_chart_hol c.1 c.2 q hIn_c_q
    let u_z : ℂ × ℂ → Fin 5 → ℂ := fun z' => atlasCoord φ5 (Q5 x c.1 c.2 z') c
    have hDiff_uz : DifferentiableAt ℂ u_z q :=
      hDiff_z.comp (f := fun z' : ℂ × ℂ => (x, z')) q
        ((differentiableAt_const x).prodMk differentiableAt_id)
    let u_ζ : ℂ → Fin 5 → ℂ := fun ζ' => u_z (q.1, ζ')
    have hIn_ζ : ∀ᶠ ζ' in 𝓝 q.2, AtlasInChart O5 (Q5 x c.1 c.2 (q.1, ζ')) c :=
      (((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
        (x := q.2)).tendsto).eventually hIn_z
    have hD_uζ : HasDerivAt u_ζ (fderiv ℂ u_z q (0, 1)) q.2 :=
      hDiff_uz.hasFDerivAt.comp_hasDerivAt q.2
        (clc_hasDerivAt_prodMk (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2))
    have huζ_V : ∀ᶠ ζ' in 𝓝 q.2, u_ζ ζ' ∈ V_sub c :=
      hD_uζ.continuousAt.eventually ((hSubm.1 c).1.mem_nhds (by simpa only [u_ζ, u_z, hAt_q] using hwV))
    have hEqEv_ζ : (fun ζ' => atlasCoord φ3 (ρPlus (c, u_ζ ζ')) (!c.2)) =ᶠ[𝓝 q.2]
        (fun ζ' => H (!c.2) (x, -ζ')) := by
      have hNorm43 : ∀ᶠ ζ' in 𝓝 q.2, ‖ζ'‖ < 4 / 3 :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by change ‖q.2‖ < 4 / 3; linarith)
      filter_upwards [hIn_ζ, huζ_V, hNorm43] with ζ' hIn' hu'V hζ'43
      have hp'V : (Q5 x c.1 c.2 (q.1, ζ')).2 ∈ V_sub (Q5 x c.1 c.2 (q.1, ζ')).1 :=
        (hxW c.1 c.2 (q.1, ζ')).1
      have hSame5 : AtlasSame O5 φ5 (Q5 x c.1 c.2 (q.1, ζ')) (c, u_ζ ζ') := ⟨hIn', rfl⟩
      have hSame3_rho : AtlasSame O3 φ3 (ρPlus (Q5 x c.1 c.2 (q.1, ζ'))) (ρPlus (c, u_ζ ζ')) :=
        hSubm.2.2.1.1 _ _ hp'V hu'V hSame5
      have hH' := hSky_H_eq x c.1 c.2 (q.1, ζ') hx_lt hx_R5 hp'V
      have hSame3_H : AtlasSame O3 φ3 (ρPlus (Q5 x c.1 c.2 (q.1, ζ'))) (!c.2, H (!c.2) (x, -ζ')) := by
        by_cases hle : ‖ζ'‖ ≤ 1
        · have hCh' : skyChart c.1 c.2 (q.1, ζ') = c := by simp [skyChart, p1Normal, hq1, hle]
          have hCo' : skyCoord c.1 c.2 (q.1, ζ') = (q.1, ζ') := by simp [skyCoord, p1Normal, hq1, hle]
          have hρ_eq : ρPlus (Q5 x c.1 c.2 (q.1, ζ')) = (!c.2, H (!c.2) (x, -ζ')) := by
            change (!(skyChart c.1 c.2 (q.1, ζ')).2,
              H (!(skyChart c.1 c.2 (q.1, ζ')).2)
                (hitBase (skyChart c.1 c.2 (q.1, ζ')) (Q5 x c.1 c.2 (q.1, ζ')).2,
                  -(Q5 x c.1 c.2 (q.1, ζ')).2 4)) = _
            rw [hH', hCh', hCo']
          rw [hρ_eq]
          have hInU : H (!c.2) (x, -ζ') ∈ U3 (!c.2) :=
            (hQuot.2.2.2.2.2.2.2.2.2.2.1 x (!c.2) (-ζ') hx_lp (by rw [norm_neg]; exact hζ'43)).1
          exact ⟨clc_mem_O_self hAtlas3 hInU, (hAtlas3.2.2.1 (!c.2)).2 _ hInU⟩
        · push Not at hle
          have hnz : ζ' ≠ 0 := by intro h0; rw [h0, norm_zero] at hle; linarith
          have hCh' : skyChart c.1 c.2 (q.1, ζ') = (c.1, !c.2) := by
            simp [skyChart, p1Normal, hq1, not_le.mpr hle]
          have hCo' : skyCoord c.1 c.2 (q.1, ζ') = (q.1, ζ'⁻¹) := by
            simp [skyCoord, p1Normal, hq1, not_le.mpr hle]
          have hρ_eq : ρPlus (Q5 x c.1 c.2 (q.1, ζ')) = (c.2, H c.2 (x, -ζ'⁻¹)) := by
            change (!(skyChart c.1 c.2 (q.1, ζ')).2,
              H (!(skyChart c.1 c.2 (q.1, ζ')).2)
                (hitBase (skyChart c.1 c.2 (q.1, ζ')) (Q5 x c.1 c.2 (q.1, ζ')).2,
                  -(Q5 x c.1 c.2 (q.1, ζ')).2 4)) = _
            rw [hH', hCh', hCo', Bool.not_not]
          rw [hρ_eq]
          have hinv_lt : ‖-ζ'⁻¹‖ < 4 / 3 := by
            rw [norm_neg, norm_inv]
            have : ‖ζ'‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hle
            linarith
          have hInU1 : H c.2 (x, -ζ'⁻¹) ∈ U3 c.2 :=
            (hQuot.2.2.2.2.2.2.2.2.2.2.1 x c.2 (-ζ'⁻¹) hx_lp hinv_lt).1
          have hInU2 : H (!c.2) (x, -ζ') ∈ U3 (!c.2) :=
            (hQuot.2.2.2.2.2.2.2.2.2.2.1 x (!c.2) (-ζ') hx_lp (by rw [norm_neg]; exact hζ'43)).1
          have hInvEq : (-ζ'⁻¹)⁻¹ = -ζ' := by rw [inv_neg, inv_inv]
          have hCrit := hQuot.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c.2 (x, -ζ'⁻¹) hx_lp
            (mem_ball_zero_iff.mpr (hinv_lt.trans (by norm_num)))
            (neg_ne_zero.mpr (inv_ne_zero hnz))
            (mem_ball_zero_iff.mpr (by rw [hInvEq, norm_neg]; linarith)) hInU1
            (by simpa only [alphaChartSwap, hInvEq] using hInU2)
          exact ⟨hCrit.1, by simpa only [alphaChartSwap, hInvEq] using hCrit.2⟩
      exact (hTrans hAtlas3 (hSymm hAtlas3 hSame3_rho) hSame3_H).2
    have hD_lhs : HasDerivAt (fun ζ' => atlasCoord φ3 (ρPlus (c, u_ζ ζ')) (!c.2))
        (fderiv ℂ (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2)) w (fderiv ℂ u_z q (0, 1))) q.2 := by
      have h1 : HasFDerivAt (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2))
          (fderiv ℂ (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2)) w) (u_ζ q.2) := by
        have hqeq : u_ζ q.2 = w := hAt_q
        rw [hqeq]; exact hRho_diff_w.hasFDerivAt
      exact h1.comp_hasDerivAt q.2 hD_uζ
    have hD_rhs : HasDerivAt (fun ζ' => H (!c.2) (x, -ζ'))
        (fderiv ℂ (H (!c.2)) (x, -q.2) (0, -1)) q.2 :=
      hHDiff_xq.hasFDerivAt.comp_hasDerivAt q.2
        (clc_hasDerivAt_prodMk (hasDerivAt_const q.2 x) (hasDerivAt_id' q.2).fun_neg)
    have hPush : fderiv ℂ (fun w' => atlasCoord φ3 (ρPlus (c, w')) (!c.2)) w (fderiv ℂ u_z q (0, 1)) =
        fderiv ℂ (H (!c.2)) (x, -q.2) (0, -1) :=
      (hD_lhs.congr_of_eventuallyEq hEqEv_ζ.symm).unique hD_rhs
    have hAnnEval := hξ_ann_spec.2.1 (fderiv ℂ u_z q (0, 1))
    rw [hPush] at hAnnEval
    have hLeg0 : α5 c w (fderiv ℂ u_z q (0, 1)) = 0 := by
      have hLeg : α5 c (atlasCoord φ5 (Q5 x c.1 c.2 q) c) (fderiv ℂ u_z q (0, 1)) = 0 :=
        hxSkyAt.2.2.1 c.1 c.2 q c hIn_c_q (0, 1)
      rwa [hAt_q] at hLeg
    have hCon0 : (∑ m : Fin 3, ξ_con m * fderiv ℂ (H (!c.2)) (x, -q.2) (0, -1) m) = 0 := by
      rw [hξ_con_dot (0, -1)]; simp [metricPair]
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hAnnEval, hLeg0, hCon0, mul_zero, sub_self]
  -- Step C: Surjectivity of fderiv (H (!c.2)) (x, -q.2) yields ξ_ann = t_sc • ξ_con!
  have hH_surj : Function.Surjective (fderiv ℂ (H (!c.2)) (x, -q.2)) := by
    let a0 : Bool := !c.2
    let lam : Fin 2 → ℂ := alphaFree a0 x
    let z0 : Fin 3 → ℂ := H a0 (x, -q.2)
    have hz0U : z0 ∈ U3 a0 :=
      (hQuot.2.2.2.2.2.2.2.2.2.2.1 x a0 (-q.2) hx_lp (by rw [norm_neg]; linarith)).1
    have hlamB : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith [hQuot.1])]
      intro A
      have hle : ‖lam A‖ ≤ ‖x‖ := by
        dsimp only [lam, alphaFree]
        split_ifs
        · exact norm_le_pi_norm x (A, 0)
        · exact norm_le_pi_norm x (A, 1)
      linarith
    have hΓp : Γ a0 lam z0 = (x, -q.2) :=
      (hH_props a0).2.2.2.1 (x, -q.2) hx_lp (mem_ball_zero_iff.mpr (by rw [norm_neg]; linarith))
    have hΓDiff : DifferentiableAt ℂ (fun u => Γ a0 lam u) z0 :=
      ((hQuot.2.2.2.2.2.2.2.1 a0).1 (lam, z0) ⟨hlamB, hz0U⟩).differentiableAt.comp
        (f := fun u : Fin 3 → ℂ => (lam, u)) z0 ((differentiableAt_const lam).prodMk differentiableAt_id)
    have hComp : HasFDerivAt (fun u => H a0 (Γ a0 lam u))
        ((fderiv ℂ (H a0) (x, -q.2)).comp (fderiv ℂ (fun u => Γ a0 lam u) z0)) z0 := by
      have h1 : HasFDerivAt (H a0) (fderiv ℂ (H a0) (x, -q.2)) (Γ a0 lam z0) := by
        rw [hΓp]; exact hHDiff_xq.hasFDerivAt
      exact h1.comp (f := fun u => Γ a0 lam u) z0 hΓDiff.hasFDerivAt
    have hEqEv : (fun u => H a0 (Γ a0 lam u)) =ᶠ[𝓝 z0] id := by
      filter_upwards [(hAtlas3.1 a0).mem_nhds hz0U] with u hu
      exact ((hH_props a0).2.2.2.2 u hu lam hlamB).2.2
    have hId := (hComp.congr_of_eventuallyEq hEqEv.symm).unique (hasFDerivAt_id z0)
    intro u
    exact ⟨fderiv ℂ (fun u' => Γ a0 lam u') z0 u,
      congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L u) hId⟩
  have hPropCov : ξ_ann = t_sc • ξ_con := by
    ext m
    obtain ⟨W, hW⟩ := hH_surj (Pi.single m (1 : ℂ))
    have hWsplit : W = (W.1, (0 : ℂ)) + (-W.2) • ((0 : Point), (-1 : ℂ)) := by
      ext <;> simp
    have hAllW : ∑ k : Fin 3, (ξ_ann k - t_sc * ξ_con k) * fderiv ℂ (H (!c.2)) (x, -q.2) W k = 0 := by
      rw [hWsplit, map_add, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      have h2 : ∑ k : Fin 3, (ξ_ann k - t_sc * ξ_con k) * ((-W.2) * fderiv ℂ (H (!c.2)) (x, -q.2) (0, -1) k) =
          (-W.2) * ∑ k : Fin 3, (ξ_ann k - t_sc * ξ_con k) * fderiv ℂ (H (!c.2)) (x, -q.2) (0, -1) k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hEq_v W.1, h2, hEq_zeta, mul_zero, add_zero]
    rw [hW] at hAllW
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hAllW
    exact sub_eq_zero.mp hAllW
  have ht_scNZ : t_sc ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hPropCov; exact hξ_ann_nz hPropCov
  have hξ_conNZ : ξ_con ≠ 0 := by
    intro h0; rw [h0, smul_zero] at hPropCov; exact hξ_ann_nz hPropCov
  -- Step D: Conclude AtlasSame (CPlus (c, w)) (Q'Plus x a (!b) (z.1, -z.2)) and AtlasMapsTo!
  have hSameC : AtlasSame (projCotO O3 φ3) (projCotPhi φ3) (CPlus (c, w)) (Q'Plus x a (!b) (z.1, -z.2)) := by
    have hyU : H (!c.2) (x, -q.2) ∈ U3 (!c.2) :=
      (hQuot.2.2.2.2.2.2.2.2.2.2.1 x (!c.2) (-q.2) hx_lp (by rw [norm_neg]; linarith)).1
    have hProp := clc_projCot_same_of_prop hAtlas3 hyU ht_scNZ hξ_conNZ hPropCov
    have hC_eq : CPlus (c, w) = ((!c.2, firstNonzeroFin3 ξ_ann),
        cotJoin (H (!c.2) (x, -q.2))
          ![ξ_ann (cotIdx1 (firstNonzeroFin3 ξ_ann)) / ξ_ann (firstNonzeroFin3 ξ_ann),
            ξ_ann (cotIdx2 (firstNonzeroFin3 ξ_ann)) / ξ_ann (firstNonzeroFin3 ξ_ann)]) := by
      change ((!c.2, firstNonzeroFin3 ξ_ann),
        cotJoin (H (!c.2) (hitBase c w, -w 4))
          ![ξ_ann (cotIdx1 (firstNonzeroFin3 ξ_ann)) / ξ_ann (firstNonzeroFin3 ξ_ann),
            ξ_ann (cotIdx2 (firstNonzeroFin3 ξ_ann)) / ξ_ann (firstNonzeroFin3 ξ_ann)]) = _
      rw [hRho_w_eq]
    have hQ'_eq : Q'Plus x a (!b) (z.1, -z.2) = ((!c.2, firstNonzeroFin3 ξ_con),
        cotJoin (H (!c.2) (x, -q.2))
          ![ξ_con (cotIdx1 (firstNonzeroFin3 ξ_con)) / ξ_con (firstNonzeroFin3 ξ_con),
            ξ_con (cotIdx2 (firstNonzeroFin3 ξ_con)) / ξ_con (firstNonzeroFin3 ξ_con)]) := by
      simp only [Q'Plus, curvedConormalSky, hP_eq, ξ_con]
    rw [hC_eq, hQ'_eq]
    exact hProp
  obtain ⟨p₀, hp₀Same, hp₀W⟩ := (hxW a b z).2
  refine ⟨p₀, hp₀Same, hp₀W, ?_⟩
  exact hTrans hCot1 (hCot2_wd p₀ (c, w) (hWsub _ hp₀W) hwV (hSymm hAtlas5 hp₀Same)) hSameC
-- Central-sky surjectivity and IsAtlasNbhd on W and W' for Q5 and Q'Plus

private lemma clc_curved_alpha_normal_core
    (hSubmCore : T_8_2_curved_alpha_submersion_core_v1)
    (hRayCan : T_4_2_ray_canonical)
    (hSkyInc : T_4_2_sky_incidence_core)
    (hTrBun : T_4_2_tractor_bundle_core)
    (hTrNorm : T_4_2_tractor_normal_core)
    (hRayFrame : T_4_2_ray_frame_core)
    (hTwist : T_4_2_ray_twist_section)
    (hRulings : T_4_2_ray_rulings)
    (hSkyKod : T_4_2_sky_kodaira)
    (hSkyConj : T_4_2_sky_canonical_conj)
    (hCentVal : T_4_2_central_sky_branch_value)
    (hInt : T_7_2_alpha_integrable)
    (hOrdCore : T_7_2_alpha_quotient_ordinary_core)
    (hCotCmp : T_8_2_cotangent_contact_comparison_v1)
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hNorm : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (hSD : IsSelfDualWeylOn Λ h ρ E) :
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T : ℝ)
      (R₀ r : ℝ) (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
      (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
      (H : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ : Bool → ℂ → Bool → ℂ)
      (V_sub W : (Bool × Bool) → Set (Fin 5 → ℂ))
      (W' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
      (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → (Bool × Bool) × (Fin 5 → ℂ)),
      let e := Equiv.refl (Bool × Bool)
      let S_can := canonicalRayTuple Λ h F γ P R T
      let U5 := fun i => canonChart R (e i)
      let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
      let φ5 := hitTransition F γ T R e
      let α5 := hilbertForm h F e
      let c5 := hitContactScale F γ T e φ5
      let Q5 := skyFamily F γ T R e
      let ρPlus := curvedAlphaSubmersion e H
      let CPlus := annihilatorMap α5 φ3 ρPlus
      let Q'Plus := curvedConormalSky E H Γ
      let μ : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ :=
        fun i jl y => (annihilatorCovector α5 φ3 ρPlus i y jl.1 jl.2)⁻¹
      IsHitFlowData h F γ ρ₀ R K T ∧
      IsTractorTransportOn Λ h R K T γ P ∧
      IsHitTransition F γ T R e φ5 ∧
      IsRayObjectT Λ S_can ∧
      RayRecoversT S_can h ∧
      IsCanonicalRayOf Λ h S_can ∧
      0 < R₀ ∧ R₀ ≤ ρ ∧
      IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ ∧
      (∀ i j y, β i j y = 0) ∧
      IsOrdinaryObject Λ U3 O3 φ3 ℓ lam aK τ β κ ∧
      IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
      markScalarCurvature h / 4 = Λ ∧
      IsHoloAtlas 5 (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) ∧
      IsHoloContact (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3) ∧
      IsAlphaSubmersion U5 O5 φ5 α5 U3 O3 φ3 V_sub ρPlus ∧
      (∀ i, W i ⊆ V_sub i) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasSame O3 φ3 (projCotProj (Q'Plus x a b z)) (ℓ x b z.2) ∧
        IsConormalToCurve φ3 (fun ζ => ℓ x b ζ) z.2 (Q'Plus x a b z)) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasMapsTo O5 φ5 (projCotO O3 φ3) (projCotPhi φ3) W CPlus
          (Q5 x a b z) (Q'Plus x a (!b) (z.1, -z.2))) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasMapsTo O5 φ5 (projCotO O3 φ3) (projCotPhi φ3) W CPlus
          (Q5 0 a (!b) (z.1, -z.2)) (Q'Plus 0 a b z)) ∧
      IsContactSkyComparison
        U5 O5 φ5 α5 c5 Q5
        (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3) Q'Plus
        id W W' CPlus f' μ := by
  have hGerm : IsMarkedEinsteinGerm Λ h := clc_isMarkedEinsteinGerm_of_normal Λ h ρ hNorm
  obtain ⟨F, γ, P, ρ₀, R, K, T, hHit, hTr, hTrans5, hRayObj, hRec, hCan⟩ :=
    clc_canonical_ray_object hRayCan hSkyInc hTrBun hTrNorm hRayFrame hTwist hRulings Λ h hGerm
  obtain ⟨R₀, r, U3, O3, φ3, Ψ, H, Γ, ℓ, lam, aK, τ, β, κ, hR₀pos, hR₀ρ, hQuot, hβ0, hOrd, hScale⟩ :=
    hOrdCore Λ h ρ E hNorm hE hSD
  have hIntRes := hInt Λ h ρ E hNorm hE hSD
  have hConnAna := hIntRes.1
  have hConn0 := hIntRes.2.1
  obtain ⟨R₀', hR₀'pos, _, hFreeProp⟩ := hIntRes.2.2.2.2.2
  have hFreeDet : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀' → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E a p).det ≠ 0 := fun a p hp1 hp2 => (hFreeProp a p hp1 hp2).1
  have hEF : ∀ x ∈ ball (0 : Point) (min ρ R), E x = F x :=
    hSubmCore.1 Λ h ρ R E F hNorm hHit.1 hE hHit.2.2.2.2.2.1
  have hScal : markScalarCurvature h / 4 = Λ :=
    clc_markScalarCurvature_of_einstein Λ h hNorm.2.1 (hNorm.2.2 0 (mem_ball_self hNorm.1)).2.2.2.1
  -- Find r_conn > 0 where frameConnMatrix ≤ 1/1000
  have hConnBall : ∃ r_c > 0, r_c ≤ ρ ∧ ∀ y ∈ ball (0 : Point) r_c, ∀ m i j : Index,
      ‖frameConnMatrix h E y m i j‖ ≤ 1 / 1000 := by
    have hEach : ∀ q : Index × Index × Index,
        ∀ᶠ y in 𝓝 (0 : Point), ‖frameConnMatrix h E y q.1 q.2.1 q.2.2‖ ≤ 1 / 1000 := by
      intro q
      have hCont := ((hConnAna 0 (mem_ball_self hNorm.1) q.1).1 q.2.1 q.2.2).continuousAt
      have hVal : frameConnMatrix h E 0 q.1 q.2.1 q.2.2 = 0 := by rw [(hConn0 q.1).1]; rfl
      have hEv := hCont.norm.eventually (Iio_mem_nhds (by change ‖frameConnMatrix h E 0 q.1 q.2.1 q.2.2‖ < 1 / 1000; rw [hVal, norm_zero]; norm_num))
      exact hEv.mono fun _ hy => le_of_lt hy
    have hAll : ∀ᶠ y in 𝓝 (0 : Point), ∀ m i j : Index, ‖frameConnMatrix h E y m i j‖ ≤ 1 / 1000 := by
      have hF : ∀ᶠ y in 𝓝 (0 : Point), ∀ q : Index × Index × Index,
          ‖frameConnMatrix h E y q.1 q.2.1 q.2.2‖ ≤ 1 / 1000 := Filter.eventually_all.mpr hEach
      exact hF.mono fun y hy m i j => hy (m, i, j)
    obtain ⟨r_c, hr_c_pos, hr_c⟩ := Metric.eventually_nhds_iff_ball.mp hAll
    exact ⟨min r_c ρ, lt_min hr_c_pos hNorm.1, min_le_right _ _, fun y hy =>
      hr_c y (Metric.ball_subset_ball (min_le_left _ _) hy)⟩
  obtain ⟨r_c, hr_c_pos, _, hConnSmall0⟩ := hConnBall
  -- Choose r_s small enough for all bounds simultaneously
  let r_lim : ℝ := min (1 / 100) (min (T / 4) (min (r_c / 12)
    (min ρ (min R (min R₀ (min R₀' (r / 3)))) / 12)))
  have hr_lim_pos : 0 < r_lim := by
    have h1 : 0 < T := by linarith [hHit.1, hHit.2.1]
    have h2 : 0 < min ρ (min R (min R₀ (min R₀' (r / 3)))) :=
      lt_min hNorm.1 (lt_min hHit.1 (lt_min hR₀pos (lt_min hR₀'pos (by linarith [hQuot.1]))))
    dsimp only [r_lim]
    exact lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  let r_s : ℝ := r_lim
  have hr_s : 0 < r_s := hr_lim_pos
  have hr_s1 : r_s ≤ 1 / 100 := min_le_left _ _
  have hr_sT : 3 * r_s < T := by
    have h1 : r_s ≤ T / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hT : 0 < T := by linarith [hHit.1, hHit.2.1]
    linarith
  have hr_s_rc : 11 * r_s < r_c := by
    have h1 : r_s ≤ r_c / 12 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hr_s2 : 11 * r_s < min ρ (min R (min R₀ (min R₀' (r / 3)))) := by
    have h1 : r_s ≤ min ρ (min R (min R₀ (min R₀' (r / 3)))) / 12 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : 0 < min ρ (min R (min R₀ (min R₀' (r / 3)))) :=
      lt_min hNorm.1 (lt_min hHit.1 (lt_min hR₀pos (lt_min hR₀'pos (by linarith [hQuot.1]))))
    linarith
  have hr_sR : r_s ≤ R := by
    have hRle : min ρ (min R (min R₀ (min R₀' (r / 3)))) ≤ R :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hConnSmall : ∀ y ∈ ball (0 : Point) (11 * r_s), ∀ m i j : Index,
      ‖frameConnMatrix h E y m i j‖ ≤ 1 / 1000 :=
    fun y hy => hConnSmall0 y (Metric.ball_subset_ball hr_s_rc.le hy)
  -- Set up abbreviations
  let e := Equiv.refl (Bool × Bool)
  let U5 := fun i => canonChart R (e i)
  let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
  let φ5 := hitTransition F γ T R e
  let α5 := hilbertForm h F e
  let c5 := hitContactScale F γ T e φ5
  let Q5 := skyFamily F γ T R e
  let V_sub : (Bool × Bool) → Set (Fin 5 → ℂ) :=
    fun i => {w | ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
  let ρPlus := curvedAlphaSubmersion e H
  let CPlus := annihilatorMap α5 φ3 ρPlus
  let Q'Plus := curvedConormalSky E H Γ
  let μ : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ :=
    fun i jl y => (annihilatorCovector α5 φ3 ρPlus i y jl.1 jl.2)⁻¹
  -- Prove IsAlphaSubmersion
  have hSubm : IsAlphaSubmersion U5 O5 φ5 α5 U3 O3 φ3 V_sub ρPlus :=
    hSubmCore.2.2 h ρ E F γ ρ₀ R K T R₀ r R₀' U3 O3 φ3 Ψ H Γ ℓ
      hE hHit hEF hQuot hConnAna hFreeDet r_s hr_s hr_s1 hr_s2 hr_sT hConnSmall hTrans5
  -- Apply T_8_2_cotangent_contact_comparison_v1 Clauses (1) and (2)
  have hAtlas5 : IsHoloAtlas 5 U5 O5 φ5 := hRayObj.1.1.1
  have hCont5 : IsHoloContact U5 O5 φ5 α5 c5 := hRayObj.1.1.2.1
  have hAtlas3 : IsHoloAtlas 3 U3 O3 φ3 := hQuot.2.2.1
  have hCot1 := hCotCmp.1 Bool U3 O3 φ3 hAtlas3
  have hCot2 := hCotCmp.2.1 (Bool × Bool) Bool U5 O5 φ5 α5 c5 U3 O3 φ3 V_sub ρPlus
    hAtlas5 hCont5 hAtlas3 hSubm
  -- Compact central sky K and injectivity of CPlus on K
  let K_sky : (Bool × Bool) → Set (Fin 5 → ℂ) :=
    fun _ => {w | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1}
  have hK_comp : ∀ i, IsCompact (K_sky i) ∧ K_sky i ⊆ V_sub i := by
    intro i
    refine ⟨?_, ?_⟩
    · let emb : ℂ × ℂ → (Fin 5 → ℂ) := fun q => ![0, 0, 0, q.1, q.2]
      have hImg : K_sky i = emb '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
        ext w; constructor
        · intro hw
          refine ⟨(w 3, w 4), ⟨mem_closedBall_zero_iff.mpr hw.2.2.2.1,
            mem_closedBall_zero_iff.mpr hw.2.2.2.2⟩, ?_⟩
          ext m; fin_cases m <;> simp [emb, hw.1, hw.2.1, hw.2.2.1]
        · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
          exact ⟨rfl, rfl, rfl, mem_closedBall_zero_iff.mp hq1, mem_closedBall_zero_iff.mp hq2⟩
      rw [hImg]
      refine ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image ?_
      refine continuous_pi fun m => ?_
      fin_cases m
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_snd
    · intro w hw
      have h0 : hitBase i w = 0 := by
        ext ⟨A, A'⟩; rcases i with ⟨c₁, c₂⟩
        cases c₁ <;> cases c₂ <;> fin_cases A <;> fin_cases A' <;>
          simp [hitBase, p1Hat, p1Other, hw.1, hw.2.1, hw.2.2.1]
      change ‖hitBase i w‖ < r_s ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4
      rw [h0, norm_zero]
      exact ⟨hr_s, by linarith [hw.2.2.2.1], by linarith [hw.2.2.2.2]⟩
  have hInjK : ∀ i₁ i₂, ∀ y₁ ∈ K_sky i₁, ∀ y₂ ∈ K_sky i₂,
      AtlasSame (projCotO O3 φ3) (projCotPhi φ3) (CPlus (i₁, y₁)) (CPlus (i₂, y₂)) →
      AtlasSame O5 φ5 (i₁, y₁) (i₂, y₂) :=
    clc_central_sky_injective hTrans h E F γ ρ₀ R K T R₀ r U3 O3 φ3 Ψ H Γ ℓ
      hHit.2.2.2.2.2.1.1 hHit hTrans5 hQuot hr_s hSubm hCot2.1
  -- Apply T_8_2_cotangent_contact_comparison_v1 Clause (3) (compact-surface extension)
  obtain ⟨W, W', f', hWsub, hWNb, hW'Nb, hMapW, hMapW', hInv1, hInv2, _⟩ :=
    hCotCmp.2.2.1 (Bool × Bool) (Bool × Fin 3) U5 O5 φ5
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) V_sub K_sky CPlus
      hAtlas5 hCot1.1 hSubm.1 hK_comp (fun i y hy => (hCot2.2.2.1 i y hy).1) hCot2.2.1
      (fun i y hy jl hjl => (hCot2.2.2.2.2.2.1 i y jl ((hK_comp i).2 hy) hjl).1) hInjK
  -- Tube lemma: for x sufficiently near 0, ALL sky points Q5 x a b z lie in V_sub AND AtlasIn O5 φ5 W!
  have hSkyInW : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      (Q5 x a b z).2 ∈ V_sub (Q5 x a b z).1 ∧ AtlasIn O5 φ5 W (Q5 x a b z) :=
    clc_sky_tube_in_W hSkyConj hCentVal h F γ ρ₀ R K T r_s U3 O3 φ3 H W
      hHit hAtlas5 hRayObj.1.1.2.2.1 hSubm hK_comp hWNb
  have hConormalLanding : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      AtlasSame O3 φ3 (projCotProj (Q'Plus x a b z)) (ℓ x b z.2) ∧
      IsConormalToCurve φ3 (fun ζ => ℓ x b ζ) z.2 (Q'Plus x a b z) :=
    clc_conormal_landing hSymm hTrans h ρ E R R₀ r R₀' U3 O3 φ3 Ψ H Γ ℓ
      hE hQuot hFreeDet r_s hr_s hr_s2
  have hSkyMapEq : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
      AtlasMapsTo O5 φ5 (projCotO O3 φ3) (projCotPhi φ3) W CPlus
        (Q5 x a b z) (Q'Plus x a (!b) (z.1, -z.2)) :=
    clc_sky_map_eq hSubmCore hSkyKod hSkyConj hSymm hTrans Λ h ρ E F γ P ρ₀ R K T R₀ r R₀'
      U3 O3 φ3 Ψ H Γ ℓ W hE hHit hEF hTrans5 hRayObj hQuot hConnAna hFreeDet
      r_s hr_s hr_s1 hr_s2 hr_sT hr_sR hConnSmall hSubm hCot1.1 hCot2.1 hCot2.2.1.1 hWsub hSkyInW
  have hSurj0 : ∀ (a b : Bool) (z : ℂ × ℂ),
      AtlasMapsTo O5 φ5 (projCotO O3 φ3) (projCotPhi φ3) W CPlus
        (Q5 0 a (!b) (z.1, -z.2)) (Q'Plus 0 a b z) := by
    intro a b z
    have h0 := hSkyMapEq.self_of_nhds a (!b) (z.1, -z.2)
    simpa only [Bool.not_not, neg_neg, Prod.mk.eta] using h0
  have hNb_W_Q5 : IsAtlasNbhd U5 O5 φ5 W {p | ∃ a b z, p = Q5 0 a b z} :=
    ⟨hWNb.1, by rintro p ⟨a, b, z, rfl⟩; exact (hSkyInW.self_of_nhds a b z).2⟩
  have hNb_W'_Q' : IsAtlasNbhd (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) W'
      {q | ∃ a b z, q = Q'Plus 0 a b z} := by
    refine ⟨hW'Nb.1, ?_⟩
    rintro q ⟨a, b, z, rfl⟩
    rcases hInv1 _ _ (hSurj0 a b z) with ⟨r₀, hr₀Same, hr₀W', _⟩
    exact ⟨r₀, hr₀Same, hr₀W'⟩
  -- Assemble IsContactSkyComparison!
  have hCmp : IsContactSkyComparison
      U5 O5 φ5 α5 c5 Q5
      (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3) Q'Plus
      id W W' CPlus f' μ := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNb_W_Q5, hNb_W'_Q',
      hMapW, hMapW', hInv1, hInv2, ?_, ?_, ?_⟩
    · intro i y jl hy hjl
      have hP := hCot2.2.2.2.1 i y jl (hWsub i hy) hjl
      exact ⟨inv_ne_zero hP.1, hP.2⟩
    · intro i₁ i₂ jl₁ jl₂ y₁ y₂ hy₁ hy₂ hSame hjl₁ hjl₂
      exact hCot2.2.2.2.2.1 i₁ i₂ jl₁ jl₂ y₁ y₂ (hWsub i₁ hy₁) (hWsub i₂ hy₂) hSame hjl₁ hjl₂
    · filter_upwards [hSkyMapEq] with x hx
      exact ⟨fun a z₁ => (a, z₁), fun b z₂ => (!b, -z₂), fun a b z => hx a b z⟩
  exact ⟨F, γ, P, ρ₀, R, K, T, R₀, r, U3, O3, φ3, Ψ, H, Γ, ℓ, lam, aK, τ, β, κ, V_sub, W, W', f',
    hHit, hTr, hTrans5, hRayObj, hRec, hCan, hR₀pos, hR₀ρ, hQuot, hβ0, hOrd, hScale, hScal,
    hCot1.1, hCot1.2, hSubm, hWsub, hConormalLanding, hSkyMapEq, hSurj0, hCmp⟩

private lemma clc_curved_alpha_general
    (hSubmCore : T_8_2_curved_alpha_submersion_core_v1)
    (hRayCan : T_4_2_ray_canonical)
    (hSkyInc : T_4_2_sky_incidence_core)
    (hTrBun : T_4_2_tractor_bundle_core)
    (hTrNorm : T_4_2_tractor_normal_core)
    (hRayFrame : T_4_2_ray_frame_core)
    (hTwist : T_4_2_ray_twist_section)
    (hRulings : T_4_2_ray_rulings)
    (hSkyKod : T_4_2_sky_kodaira)
    (hSkyConj : T_4_2_sky_canonical_conj)
    (hCentVal : T_4_2_central_sky_branch_value)
    (hInt : T_7_2_alpha_integrable)
    (hOrdCore : T_7_2_alpha_quotient_ordinary_core)
    (hOrd : T_7_2_alpha_quotient_ordinary)
    (hCotCmp : T_8_2_cotangent_contact_comparison_v1)
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans)
    (Λ : ℂ) (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g)
    (hPos : IsPurePositiveChiralRecord Λ g) :
    markScalarCurvature g / 4 = Λ ∧
    ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
      IsMarkedEinsteinGerm Λ h ∧ IsMarkedNormalEinsteinOn Λ h ρ ∧ IsRadialFrameOn h ρ E ∧
      FixedMarkIsometric g h ∧ FixedMarkIsometric h g ∧ IsSelfDualWeylOn Λ h ρ E ∧
      ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
        (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ₀ R K T : ℝ)
        (R₀ r : ℝ) (U3 : Bool → Set (Fin 3 → ℂ)) (O3 : Bool → Bool → Set (Fin 3 → ℂ))
        (φ3 : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
        (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
        (H : Bool → Point × ℂ → Fin 3 → ℂ)
        (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
        (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
        (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
        (aK : Bool → (Fin 3 → ℂ) → ℂ)
        (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
        (β : Bool → Bool → (Fin 3 → ℂ) → ℂ)
        (κ : Bool → ℂ → Bool → ℂ)
        (V_sub W : (Bool × Bool) → Set (Fin 5 → ℂ))
        (W' : (Bool × Fin 3) → Set (Fin 5 → ℂ))
        (f' : (Bool × Fin 3) × (Fin 5 → ℂ) → (Bool × Bool) × (Fin 5 → ℂ)),
        let e := Equiv.refl (Bool × Bool)
        let S_can := canonicalRayTuple Λ h F γ P R T
        let U5 := fun i => canonChart R (e i)
        let O5 := fun i j => hitOverlap F γ T R (e i) (e j)
        let φ5 := hitTransition F γ T R e
        let α5 := hilbertForm h F e
        let c5 := hitContactScale F γ T e φ5
        let Q5 := skyFamily F γ T R e
        let ρPlus := curvedAlphaSubmersion e H
        let CPlus := annihilatorMap α5 φ3 ρPlus
        let Q'Plus := curvedConormalSky E H Γ
        let μ : (Bool × Bool) → (Bool × Fin 3) → (Fin 5 → ℂ) → ℂ :=
          fun i jl y => (annihilatorCovector α5 φ3 ρPlus i y jl.1 jl.2)⁻¹
        IsHitFlowData h F γ ρ₀ R K T ∧
        IsTractorTransportOn Λ h R K T γ P ∧
        IsRayObjectT Λ S_can ∧
        RayRecoversT S_can h ∧
        IsCanonicalRayOf Λ h S_can ∧
        0 < R₀ ∧ R₀ ≤ ρ ∧
        IsShortLeafQuotient h E R₀ r U3 O3 φ3 Ψ H Γ ℓ ∧
        (∀ i j y, β i j y = 0) ∧
        IsOrdinaryObject Λ U3 O3 φ3 ℓ lam aK τ β κ ∧
        IsOrdinaryPhysicalScale O3 φ3 ℓ lam aK τ h ∧
        markScalarCurvature h / 4 = Λ ∧
        IsAlphaSubmersion U5 O5 φ5 α5 U3 O3 φ3 V_sub ρPlus ∧
        (∀ i, W i ⊆ V_sub i) ∧
        IsContactSkyComparison
          U5 O5 φ5 α5 c5 Q5
          (projCotU U3) (projCotO O3 φ3) (projCotPhi φ3) projCotAlpha (projCotC φ3) Q'Plus
          id W W' CPlus f' μ := by
  have hScal_g : markScalarCurvature g / 4 = Λ :=
    clc_markScalarCurvature_of_einstein Λ g hg.2.2.1 (hg.2.2.2.self_of_nhds)
  obtain ⟨h, ρ, _, _, E, _, _, _, _, _, _, _, _, _, _, _, _,
    hhGerm, hhNorm, hhE, hgh, hhg, hSD, _, _, _, _, _, _⟩ := hOrd Λ g hg hPos
  obtain ⟨F, γ, P, ρ₀, R, K, T, R₀, r, U3, O3, φ3, Ψ, H, Γ, ℓ, lam, aK, τ, β, κ, V_sub, W, W', f',
    hHit, hTr, _, hRayObj, hRec, hCan, hR₀pos, hR₀ρ, hQuot, hβ0, hOrdObj, hScale, hScal_h,
    _, _, hSubm, hWsub, _, _, _, hCmp⟩ :=
    clc_curved_alpha_normal_core hSubmCore hRayCan hSkyInc hTrBun hTrNorm hRayFrame hTwist hRulings
      hSkyKod hSkyConj hCentVal hInt hOrdCore hCotCmp hSymm hTrans Λ h ρ E hhNorm hhE hSD
  exact ⟨hScal_g, h, ρ, E, hhGerm, hhNorm, hhE, hgh, hhg, hSD,
    F, γ, P, ρ₀, R, K, T, R₀, r, U3, O3, φ3, Ψ, H, Γ, ℓ, lam, aK, τ, β, κ, V_sub, W, W', f',
    hHit, hTr, hRayObj, hRec, hCan, hR₀pos, hR₀ρ, hQuot, hβ0, hOrdObj, hScale, hScal_h,
    hSubm, hWsub, hCmp⟩

/-! ### Main Theorem Assembly -/

theorem S_8_2_curved_alpha_submersion_v1_v1
    (hSubmCore : T_8_2_curved_alpha_submersion_core_v1)
    (hRayCan : T_4_2_ray_canonical)
    (hSkyInc : T_4_2_sky_incidence_core)
    (hTrBun : T_4_2_tractor_bundle_core)
    (hTrNorm : T_4_2_tractor_normal_core)
    (hRayFrame : T_4_2_ray_frame_core)
    (hTwist : T_4_2_ray_twist_section)
    (hRulings : T_4_2_ray_rulings)
    (hSkyKod : T_4_2_sky_kodaira)
    (hSkyConj : T_4_2_sky_canonical_conj)
    (hCentVal : T_4_2_central_sky_branch_value)
    (hInt : T_7_2_alpha_integrable)
    (hOrdCore : T_7_2_alpha_quotient_ordinary_core)
    (hOrd : T_7_2_alpha_quotient_ordinary)
    (hCotCmp : T_8_2_cotangent_contact_comparison_v1)
    (hSymm : T_holo_atlas_same_symm)
    (hTrans : T_holo_atlas_same_trans) :
    T_8_2_curved_alpha_submersion_v1 :=
  ⟨fun Λ h ρ R E F hNorm hR hE hF => hSubmCore.1 Λ h ρ R E F hNorm hR hE hF,
   fun Λ h ρ E hNorm hE hSD =>
     clc_curved_alpha_normal_core hSubmCore hRayCan hSkyInc hTrBun hTrNorm hRayFrame hTwist hRulings
       hSkyKod hSkyConj hCentVal hInt hOrdCore hCotCmp hSymm hTrans Λ h ρ E hNorm hE hSD,
   fun Λ g hg hPos =>
     clc_curved_alpha_general hSubmCore hRayCan hSkyInc hTrBun hTrNorm hRayFrame hTwist hRulings
       hSkyKod hSkyConj hCentVal hInt hOrdCore hOrd hCotCmp hSymm hTrans Λ g hg hPos⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
