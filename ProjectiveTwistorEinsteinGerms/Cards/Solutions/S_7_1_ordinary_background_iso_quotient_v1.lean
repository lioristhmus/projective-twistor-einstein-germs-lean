module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_background_iso_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_background_einstein
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_integrable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_quotient_ordinary_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_form_descent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_universal_calibration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_two_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_isometry_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_incidence_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_quotient_background_iso

/-!
# Proof of `T_7_1_ordinary_background_iso_quotient` (Boundary B1 / §7.1 Milestone)

Combines:
* `T_7_1_ordinary_incidence_pullback` (physical scale `(g, E_W, u_W, k_W)` and incidence pullbacks);
* `T_7_1_ordinary_background_einstein` (Einstein metric `g`, `Λ = markScalarCurvature g / 4`,
  `germMinusRecord = 0`, comparison naturality, and uniqueness of the root/κ-calibrated bundle lift);
* `T_7_2_alpha_quotient_ordinary`, `T_7_2_alpha_integrable`, `T_7_2_alpha_quotient_ordinary_core`,
  `T_7_2_alpha_form_descent`, `T_7_2_universal_calibration` (fixed-mark isometric marked normal
  representative `(h, E_q)` and separated two-chart short alpha-leaf quotient `Z(h)`);
* `T_7_1_isometry_spin_gauge_lift` (analytic `SL(2, ℂ) × SL(2, ℂ)` lift `(A, B)` of the isometry
  `χ : (h, E_q) → (g, E_W)`);
* `T_cousin_p1_two_chart` (splitting the pulled-back `L^{-6}` cocycle `β` on `ℙ¹` into a
  two-chart holomorphic cocycle `β_pulled` on `Z(h)` with explicit cochain `B_co`);
* `T_7_1_ordinary_quotient_background_iso` (fixed-mark 3D biholomorphism and calibrated bundle
  isomorphism `Z(h) ≃ W` preserving `lam`, `aK`, `τ`, `κ`);
* `T_2_3_ordinary_comparable_equiv` (symmetry of `OrdinaryComparable` to produce the explicit
  fixed-mark comparison `(ψ, V, V', f, f')` from `W` to `Z(h)` and `τ`-preservation for every
  root- and `κ`-calibrated lift).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

private theorem biq_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem biq_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem biq_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  exact ⟨h2.1, by rw [← h2.2, hpq.2, hqr.2]⟩

private theorem biq_atlasInChart_mem_U {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i : ι} (hi : AtlasInChart O p i) :
    atlasCoord φ p i ∈ U i :=
  (hA.2.1 i p.1).2 (hA.2.2.2.2.1 p.1 i hi)

private theorem biq_atlasSame_inChart {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hqp := biq_atlasSame_symm hA hpq
  have h1 : φ q.1 p.1 q.2 ∈ O p.1 i := by rw [hqp.2]; exact hi
  have h2 := hA.2.2.2.2.2.2.1 q.1 p.1 i q.2 hqp.1 h1
  exact ⟨h2.1, by dsimp only [atlasCoord]; rw [← h2.2, hqp.2]⟩

private theorem biq_atlasInChart_transition {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hi, rfl⟩
  have h2 := biq_atlasSame_inChart hA h1 hj
  exact ⟨h2.1, h2.2⟩

private theorem biq_atlasInChart_self {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {j : ι} (hj : AtlasInChart O p j) :
    AtlasInChart O p p.1 ∧ atlasCoord φ p p.1 = p.2 := by
  have hpU : p.2 ∈ U p.1 := (hA.2.1 p.1 j).2 hj
  exact ⟨by dsimp only [AtlasInChart]; rw [(hA.2.2.1 p.1).1]; exact hpU, (hA.2.2.1 p.1).2 p.2 hpU⟩

private theorem biq_lam_self {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {lam : ι → ι → (Fin n → ℂ) → ℂ} (_hA : IsHoloAtlas n U O φ)
    (hL : IsHoloLineBundle U O φ lam) {i : ι} {y : Fin n → ℂ} (hy : y ∈ U i) :
    lam i i y = 1 :=
  hL.2.1 i y hy

private theorem biq_β_self {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hL : IsHoloLineBundle U O φ lam)
    (hβ : ∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
      β i l y = β i j y + lam i j y ^ 6 * β j l (φ i j y))
    {i : ι} {y : Fin 3 → ℂ} (hy : y ∈ U i) :
    β i i y = 0 := by
  have hOii : y ∈ O i i := by rw [(hA.2.2.1 i).1]; exact hy
  have hcoc := hβ i i i y hOii (by rw [(hA.2.2.1 i).2 y hy]; exact hOii)
  rw [(hA.2.2.1 i).2 y hy, biq_lam_self hA hL hy, one_pow, one_mul] at hcoc
  linear_combination -hcoc

private theorem biq_isAtlasHolAt_change_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {f : E → ι × (Fin n → ℂ)} {x : E} {i j : ι}
    (hA : IsHoloAtlas n U O φ) (hf : IsAtlasHolAt O φ f x j) (hi : AtlasInChart O (f x) i) :
    IsAtlasHolAt O φ f x i := by
  have hxj : AtlasInChart O (f x) j := hf.1.self_of_nhds
  have hji : atlasCoord φ (f x) j ∈ O j i := (biq_atlasInChart_transition hA hxj hi).1
  have hcont : ContinuousAt (fun y => atlasCoord φ (f y) j) x := hf.2.continuousAt
  have hmem : ∀ᶠ y in 𝓝 x, atlasCoord φ (f y) j ∈ O j i :=
    hcont.eventually ((hA.2.1 j i).1.mem_nhds hji)
  have hni : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) i ∧
      atlasCoord φ (f y) i = φ j i (atlasCoord φ (f y) j) := by
    filter_upwards [hf.1, hmem] with y hyj hyji
    have htr := hA.2.2.2.2.2.2.1 (f y).1 j i (f y).2 hyj hyji
    exact ⟨htr.1, by dsimp only [atlasCoord]; exact htr.2.symm⟩
  refine ⟨hni.mono fun _ h => h.1, ?_⟩
  have hφ_diff : DifferentiableAt ℂ (φ j i) (atlasCoord φ (f x) j) :=
    (hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hji)
  exact (hφ_diff.comp x hf.2).congr_of_eventuallyEq (hni.mono fun _ h => h.2)

private theorem biq_metric_orthonormal_bilinear {g : Matrix Index Index ℂ}
    {E : Matrix Index Index ℂ} (hOrtho : Eᵀ * g * E = metric) (v v' : MPt) :
    ∑ c, ∑ d, E.mulVec v c * g c d * E.mulVec v' d =
      ∑ c, ∑ d, v c * metric c d * v' d := by
  have hentry : ∀ a b, ∑ c, ∑ d, E c a * g c d * E d b = metric a b := by
    intro a b
    have h := congrFun (congrFun hOrtho a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc] at h
    rw [Finset.sum_comm] at h
    simpa [mul_assoc] using h
  calc
    ∑ c, ∑ d, E.mulVec v c * g c d * E.mulVec v' d
        = ∑ c, ∑ d, ∑ a, ∑ b, v a * (E c a * g c d * E d b) * v' b := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
    _ = ∑ c, ∑ a, ∑ d, ∑ b, v a * (E c a * g c d * E d b) * v' b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, v a * (E c a * g c d * E d b) * v' b := Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ b, ∑ d, v a * (E c a * g c d * E d b) * v' b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, v a * (E c a * g c d * E d b) * v' b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, v a * (∑ c, ∑ d, E c a * g c d * E d b) * v' b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a, ∑ b, v a * metric a b * v' b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hentry a b]

private theorem biq_metric_det_ne_zero : (FixedTangent.metric).det ≠ 0 := by
  have hsq : FixedTangent.metric * FixedTangent.metric = 1 := by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      FixedTangent.metric, FixedTangent.epsilonLower]
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp
  intro h0
  have h1 := congrArg Matrix.det hsq
  rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
  exact zero_ne_one h1

private theorem biq_ortho_det_ne_zero {h E : Matrix Index Index ℂ}
    (hOrtho : Eᵀ * h * E = metric) : E.det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det hOrtho
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at h1
  exact biq_metric_det_ne_zero h1.symm

private theorem biq_norm_inv_lt {ζ : ℂ} (h : (2 / 7 : ℝ) < ‖ζ‖) : ‖ζ⁻¹‖ < (7 / 2 : ℝ) := by
  have hpos : (0 : ℝ) < ‖ζ‖ := lt_trans (by norm_num) h
  rw [norm_inv, inv_lt_comm₀ hpos (by norm_num)]
  linarith

private theorem biq_lt_norm_inv {ζ : ℂ} (h0 : ζ ≠ 0) (h : ‖ζ‖ < (7 / 2 : ℝ)) :
    (2 / 7 : ℝ) < ‖ζ⁻¹‖ := by
  have hpos : (0 : ℝ) < ‖ζ‖ := norm_pos_iff.2 h0
  rw [norm_inv, lt_inv_comm₀ (by norm_num) hpos]
  linarith

private theorem biq_diffAt_pow6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) :
    DifferentiableAt ℂ (fun y => f y ^ 6) x := by
  have h2 := hf.mul hf
  have h4 := h2.mul h2
  have h6 := h4.mul h2
  refine h6.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  change f y ^ 6 = (f y * f y * (f y * f y)) * (f y * f y)
  ring

private theorem biq_shrink_normal {Λ : ℂ} {h : MetricField} {ρ ρ' : ℝ}
    (hN : IsMarkedNormalEinsteinOn Λ h ρ) (hpos : 0 < ρ') (hle : ρ' ≤ ρ) :
    IsMarkedNormalEinsteinOn Λ h ρ' :=
  ⟨hpos, hN.2.1, fun x hx => hN.2.2 x (Metric.ball_subset_ball hle hx)⟩

private theorem biq_shrink_radial {h : MetricField} {ρ ρ' : ℝ}
    {E : Point → Matrix Index Index ℂ}
    (hR : IsRadialFrameOn h ρ E) (hle : ρ' ≤ ρ) :
    IsRadialFrameOn h ρ' E :=
  ⟨hR.1, fun x hx => hR.2 x (Metric.ball_subset_ball hle hx)⟩

/-- Proof of Boundary B1 (`T_7_1_ordinary_background_iso_quotient`). -/
theorem S_7_1_ordinary_background_iso_quotient_v1
    (hOrdBE : T_7_1_ordinary_background_einstein)
    (hQuotOrd : T_7_2_alpha_quotient_ordinary)
    (hAlphaInt : T_7_2_alpha_integrable)
    (hQuotCore : T_7_2_alpha_quotient_ordinary_core)
    (hFormDesc : T_7_2_alpha_form_descent)
    (hUnivCal : T_7_2_universal_calibration)
    (hCousin : T_cousin_p1_two_chart)
    (hCompEquiv : T_2_3_ordinary_comparable_equiv)
    (hSpinLift : T_7_1_isometry_spin_gauge_lift)
    (hIncPull : T_7_1_ordinary_incidence_pullback)
    (hQuotIso : T_7_1_ordinary_quotient_background_iso) :
    T_7_1_ordinary_background_iso_quotient := by
  intro ι Λ U O φ ℓ lam aK τ β κ hObj
  have hUnlab : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ := hObj.1
  have hPart : IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ := hUnlab.1
  have hAtlas : IsHoloAtlas 3 U O φ := hPart.1
  have hLamW : IsHoloLineBundle U O φ lam := hPart.2.1
  have hAKW_diff : ∀ i, DifferentiableOn ℂ (aK i) (U i) ∧ ∀ y ∈ U i, aK i y ≠ 0 :=
    hPart.2.2.2.2.2.1
  have hτW_diff : ∀ i, DifferentiableOn ℂ (τ i) (U i) := hPart.2.2.2.2.2.2.2.1
  have hβW_diff : ∀ i j, DifferentiableOn ℂ (β i j) (O i j) :=
    hPart.2.2.2.2.2.2.2.2.2.1
  have hβW_coc : ∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
      β i l y = β i j y + lam i j y ^ 6 * β j l (φ i j y) :=
    hPart.2.2.2.2.2.2.2.2.2.2.1
  -- Step 1: Physical scale `(r_W, g, E_W, u_W, k_W)` and incidence pullbacks for `W`
  obtain ⟨r_W, g, E_W, u_W, k_W, hr_W, hHolW, hg_an, hg_symm, hg0, hEW_an, hEW0, hEW_ortho,
    hAtW, hkW0, hkW_diff, _, hPullW⟩ := hIncPull hUnlab
  have hgPhys : IsOrdinaryPhysicalScale O φ ℓ lam aK τ g := by
    refine ⟨fun i j => hg_an i j 0 (mem_ball_self hr_W), ?_⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : MPt) hr_W) fun x hx => ?_
    let Ex : MPt →L[ℂ] MPt := (Matrix.mulVecLin (E_W x)).toContinuousLinearMap
    let m : MPt → Bool → ℂ → ι × (Fin 3 → ℂ) := fun y a ζ => ℓ (x + Ex y) a ζ
    have hW_mem : (fun y : MPt => x + Ex y) ⁻¹' ball (0 : MPt) r_W ∈ 𝓝 (0 : MPt) := by
      have hcont : Continuous (fun y : MPt => x + Ex y) := continuous_const.add Ex.continuous
      exact (isOpen_ball.preimage hcont).mem_nhds (by simpa [Ex] using hx)
    have hm0 : m 0 = ℓ x := by funext a ζ; simp [m, Ex]
    have hm_eq : m = fun y => ℓ (x + (E_W x).mulVec y) := rfl
    refine ⟨Ex, m, k_W x, u_W x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v v'
      exact biq_metric_orthonormal_bilinear (hEW_ortho x hx).2 v v'
    · refine ⟨(fun y : MPt => x + Ex y) ⁻¹' ball (0 : MPt) r_W, hW_mem, fun a p hp => ?_⟩
      obtain ⟨j, hj⟩ := hHolW a (x + Ex p.1, p.2) ⟨hp.1, Set.mem_univ _⟩
      have hmap_diff : DifferentiableAt ℂ (fun q : MPt × ℂ => (x + Ex q.1, q.2)) p :=
        ((differentiableAt_const x).add (Ex.differentiableAt.comp p differentiableAt_fst)).prodMk
          differentiableAt_snd
      have hcomp : DifferentiableAt ℂ
          ((fun q : MPt × ℂ => atlasCoord φ (ℓ q.1 a q.2) j) ∘ (fun q : MPt × ℂ => (x + Ex q.1, q.2))) p :=
        hj.2.comp p hmap_diff
      exact ⟨j, hmap_diff.continuousAt.eventually hj.1, hcomp⟩
    · refine Filter.mem_of_superset hW_mem fun y hy a ζ => ⟨a, ζ, ?_⟩
      obtain ⟨j, hj⟩ := hHolW a (x + Ex y, ζ) ⟨hy, Set.mem_univ _⟩
      have hpU : (ℓ (x + Ex y) a ζ).2 ∈ U (ℓ (x + Ex y) a ζ).1 :=
        (hAtlas.2.1 _ j).2 hj.1.self_of_nhds
      exact biq_atlasSame_refl hAtlas hpU
    · rw [hm0]; exact (hAtW x hx).1
    · rw [hm_eq]; exact (hAtW x hx).2.1
    · rw [hm0]; exact (hAtW x hx).2.2.1
    · rw [hm_eq]; exact (hAtW x hx).2.2.2
  -- Step 2: Background Einstein metric `g`, label `Λ`, vanishing negative free records, and
  -- fixed-mark isometric marked normal Einstein representative `(h, ρ, E_q)`
  have hgBE := (hOrdBE.2.1 hObj).2 g hgPhys
  have hΛ_eq : Λ = markScalarCurvature g / 4 := hgBE.2.1
  have hgEinst : IsMarkedEinsteinGerm Λ g := hgBE.2.2.1
  have hgMinus0 : ∀ n : ℕ, germMinusRecord Λ g n = 0 := hgBE.2.2.2.2.2
  obtain ⟨h, ρ, _, _, E_q, _, _, _, _, _, _, _, _, _, _, _, _,
    hhEinst, hhNorm, hEqRad, hIso_gh, hIso_hg, hNegWeyl0, _, _, _, _, _, _⟩ :=
    hQuotOrd Λ g hgEinst hgMinus0
  -- Step 3: Spin-frame lift `(r₁, A, B)` of the fixed-mark isometry `χ : (h, E_q) → (g, E_W)`
  have hIso_hg_saved : FixedMarkIsometric h g := hIso_hg
  obtain ⟨χ, hχ_an0, hχ0, hχ_fderiv0, hχ_pull⟩ := hIso_hg
  let ρ₀ : ℝ := min r_W ρ
  have hρ₀_pos : 0 < ρ₀ := lt_min hr_W hhNorm.1
  have hρ₀_le_rW : ρ₀ ≤ r_W := min_le_left _ _
  have hρ₀_le_ρ : ρ₀ ≤ ρ := min_le_right _ _
  obtain ⟨r₁, A, B, hr₁_pos, hr₁_le_ρ₀, hχ_an, hχ_ball_pull, hA_an, hB_an, hA0, hB0, hAB_eq,
    _, hLift_an, hLift_laws, hLift_swap⟩ :=
    hSpinLift g h E_W E_q ρ₀ χ hρ₀_pos
      (fun i j => (hg_an i j).mono (Metric.ball_subset_ball hρ₀_le_rW))
      (fun x hx => hg_symm x (Metric.ball_subset_ball hρ₀_le_rW hx))
      (fun i j x hx => (hhNorm.2.2 x (Metric.ball_subset_ball hρ₀_le_ρ hx)).1 i j)
      (fun x hx => (hhNorm.2.2 x (Metric.ball_subset_ball hρ₀_le_ρ hx)).2.2.1)
      (fun i j => (hEW_an i j).mono (Metric.ball_subset_ball hρ₀_le_rW))
      hEW0
      (fun x hx => (hEW_ortho x (Metric.ball_subset_ball hρ₀_le_rW hx)).2)
      (fun i j x hx => (hEqRad.2 x (Metric.ball_subset_ball hρ₀_le_ρ hx)).1 i j)
      hEqRad.1
      (fun x hx => (hEqRad.2 x (Metric.ball_subset_ball hρ₀_le_ρ hx)).2.1)
      hχ_an0 hχ0 hχ_fderiv0 hχ_pull
  have hχ_in_rW : ∀ x ∈ ball (0 : Point) r₁, χ x ∈ ball (0 : Point) r_W :=
    fun x hx => Metric.ball_subset_ball hρ₀_le_rW (hχ_ball_pull x hx).1
  -- Step 4: Pull back `β` to `Point × ℂ` and split along `ℙ¹` via `T_cousin_p1_two_chart`
  let F_inc : Bool → Point × ℂ → ι × (Fin 3 → ℂ) :=
    fun s p => ℓ (χ p.1) s (spinMobius (B p.1) s p.2)
  let k_inc : Bool → ι → Point × ℂ → ℂ :=
    fun s i p => spinMobiusMult (B p.1) s p.2 * k_W (χ p.1) s (spinMobius (B p.1) s p.2) i
  have hF_hol : ∀ (s : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) r₁ → p.2 ∈ ball (0 : ℂ) 4 →
      ∃ j, IsAtlasHolAt O φ (F_inc s) p j := by
    intro s p hp1 hp2
    obtain ⟨j, hj⟩ := hHolW s (spinIncidenceLift χ B s p) ⟨hχ_in_rW p.1 hp1, Set.mem_univ _⟩
    have hΦ_diff : DifferentiableAt ℂ (spinIncidenceLift χ B s) p :=
      ((hLift_an s).2.2 p ⟨hp1, hp2⟩).differentiableAt
    exact ⟨j, hΦ_diff.continuousAt.eventually hj.1, hj.2.comp p hΦ_diff⟩
  have hF_swap_same : ∀ (s : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) r₁ →
      (2 / 7 : ℝ) < ‖p.2‖ → ‖p.2‖ < (7 / 2 : ℝ) →
      AtlasSame O φ (F_inc s p) (F_inc (!s) (p.1, p.2⁻¹)) := by
    intro s p hp1 hgt hlt
    have hpne : p.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have hp_b4 : p.2 ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
    have hpinv_b4 : p.2⁻¹ ∈ ball (0 : ℂ) 4 := by
      rw [mem_ball_zero_iff]; linarith [biq_norm_inv_lt hgt]
    cases s with
    | false =>
      have hsp := hLift_swap p.1 p.2 hp1 hp_b4 hpne hpinv_b4
      have hp1same : P1Same false (spinMobius (B p.1) false p.2)
          true (spinMobius (B p.1) true p.2⁻¹) :=
        Or.inr ⟨by decide, hsp.1, hsp.2.1.symm⟩
      exact (hAtW (χ p.1) (hχ_in_rW p.1 hp1)).1.1 _ _ _ _ hp1same
    | true =>
      have hsp := hLift_swap p.1 p.2⁻¹ hp1 hpinv_b4 (inv_ne_zero hpne) (by rwa [inv_inv])
      rw [inv_inv] at hsp
      have hp1same : P1Same false (spinMobius (B p.1) false p.2⁻¹)
          true (spinMobius (B p.1) true p.2) :=
        Or.inr ⟨by decide, hsp.1, hsp.2.1.symm⟩
      exact biq_atlasSame_symm hAtlas ((hAtW (χ p.1) (hχ_in_rW p.1 hp1)).1.1 _ _ _ _ hp1same)
  have hk_swap : ∀ (s : Bool) (i : ι) (p : Point × ℂ), p.1 ∈ ball (0 : Point) r₁ →
      (2 / 7 : ℝ) < ‖p.2‖ → ‖p.2‖ < (7 / 2 : ℝ) →
      AtlasInChart O (F_inc s p) i →
      k_inc s i p = p.2 * k_inc (!s) i (p.1, p.2⁻¹) := by
    intro s i p hp1 hgt hlt hi
    have hpne : p.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    have hp_b4 : p.2 ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
    have hpinv_b4 : p.2⁻¹ ∈ ball (0 : ℂ) 4 := by
      rw [mem_ball_zero_iff]; linarith [biq_norm_inv_lt hgt]
    have hi_sw : AtlasInChart O (F_inc (!s) (p.1, p.2⁻¹)) i :=
      (biq_atlasSame_inChart hAtlas (hF_swap_same s p hp1 hgt hlt) hi).1
    cases s with
    | false =>
      have hsp := hLift_swap p.1 p.2 hp1 hp_b4 hpne hpinv_b4
      have htw := (hAtW (χ p.1) (hχ_in_rW p.1 hp1)).2.2.1.2.2.1
        (spinMobius (B p.1) false p.2) i hsp.1 hi (by rw [hsp.2.1]; exact hi_sw)
      rw [hsp.2.1] at htw
      dsimp only [k_inc]
      simp only [Bool.not_false]
      rw [htw, ← mul_assoc, hsp.2.2]
      ring
    | true =>
      have hsp := hLift_swap p.1 p.2⁻¹ hp1 hpinv_b4 (inv_ne_zero hpne) (by rwa [inv_inv])
      rw [inv_inv] at hsp
      have htw := (hAtW (χ p.1) (hχ_in_rW p.1 hp1)).2.2.1.2.2.1
        (spinMobius (B p.1) false p.2⁻¹) i hsp.1 hi_sw (by rw [hsp.2.1]; exact hi)
      rw [hsp.2.1] at htw
      have hmul : spinMobiusMult (B p.1) true p.2 =
          p.2 * (spinMobiusMult (B p.1) false p.2⁻¹ * spinMobius (B p.1) false p.2⁻¹) := by
        calc
          spinMobiusMult (B p.1) true p.2
              = p.2 * (p.2⁻¹ * spinMobiusMult (B p.1) true p.2) := by
                rw [← mul_assoc, mul_inv_cancel₀ hpne, one_mul]
          _ = p.2 * (spinMobiusMult (B p.1) false p.2⁻¹ * spinMobius (B p.1) false p.2⁻¹) := by
                rw [← hsp.2.2]
      dsimp only [k_inc]
      simp only [Bool.not_true]
      rw [htw, hmul]
      ring
  let W_cov : Bool → ι → Set (Point × ℂ) := fun s i =>
    {p : Point × ℂ | p.1 ∈ ball (0 : Point) r₁ ∧
      ((‖p.2‖ < (7 / 2 : ℝ) ∧ AtlasInChart O (F_inc s p) i) ∨
       ((2 / 7 : ℝ) < ‖p.2‖ ∧ AtlasInChart O (F_inc (!s) (p.1, p.2⁻¹)) i))}
  have hW_lt : ∀ {s i p}, p ∈ W_cov s i → ‖p.2‖ < (7 / 2 : ℝ) → AtlasInChart O (F_inc s p) i := by
    intro s i p hp hlt
    rcases hp.2 with ⟨_, hi⟩ | ⟨hgt, hi_sw⟩
    · exact hi
    · exact (biq_atlasSame_inChart hAtlas
        (biq_atlasSame_symm hAtlas (hF_swap_same s p hp.1 hgt hlt)) hi_sw).1
  have hW_gt : ∀ {s i p}, p ∈ W_cov s i → (2 / 7 : ℝ) < ‖p.2‖ →
      AtlasInChart O (F_inc (!s) (p.1, p.2⁻¹)) i := by
    intro s i p hp hgt
    rcases hp.2 with ⟨hlt, hi⟩ | ⟨_, hi_sw⟩
    · exact (biq_atlasSame_inChart hAtlas (hF_swap_same s p hp.1 hgt hlt) hi).1
    · exact hi_sw
  have hW_open : ∀ s i, IsOpen (W_cov s i) := by
    intro s i
    rw [isOpen_iff_mem_nhds]
    intro p hp
    rcases hp.2 with ⟨hlt, hi⟩ | ⟨hgt, hi_sw⟩
    · have hp_b4 : p.2 ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
      obtain ⟨j, hj⟩ := hF_hol s p hp.1 hp_b4
      have hhol_i := biq_isAtlasHolAt_change_chart hAtlas hj hi
      have h1 : ∀ᶠ q : Point × ℂ in 𝓝 p, q.1 ∈ ball (0 : Point) r₁ :=
        continuousAt_fst.eventually (isOpen_ball.mem_nhds hp.1)
      have h2 : ∀ᶠ q : Point × ℂ in 𝓝 p, ‖q.2‖ < (7 / 2 : ℝ) :=
        (continuousAt_snd.norm).eventually (isOpen_Iio.mem_nhds hlt)
      filter_upwards [h1, h2, hhol_i.1] with q hq1 hq2 hqi
      exact ⟨hq1, Or.inl ⟨hq2, hqi⟩⟩
    · have hpne : p.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have hpinv_b4 : p.2⁻¹ ∈ ball (0 : ℂ) 4 := by
        rw [mem_ball_zero_iff]; linarith [biq_norm_inv_lt hgt]
      obtain ⟨j, hj⟩ := hF_hol (!s) (p.1, p.2⁻¹) hp.1 hpinv_b4
      have hhol_i := biq_isAtlasHolAt_change_chart hAtlas hj hi_sw
      have hsw_cont : ContinuousAt (fun q : Point × ℂ => (q.1, q.2⁻¹)) p :=
        continuousAt_fst.prodMk (continuousAt_snd.inv₀ hpne)
      have hcomp_in : ∀ᶠ q : Point × ℂ in 𝓝 p, AtlasInChart O (F_inc (!s) (q.1, q.2⁻¹)) i :=
        hsw_cont.eventually hhol_i.1
      have h1 : ∀ᶠ q : Point × ℂ in 𝓝 p, q.1 ∈ ball (0 : Point) r₁ :=
        continuousAt_fst.eventually (isOpen_ball.mem_nhds hp.1)
      have h2 : ∀ᶠ q : Point × ℂ in 𝓝 p, (2 / 7 : ℝ) < ‖q.2‖ :=
        (continuousAt_snd.norm).eventually (isOpen_Ioi.mem_nhds hgt)
      filter_upwards [h1, h2, hcomp_in] with q hq1 hq2 hqi
      exact ⟨hq1, Or.inr ⟨hq2, hqi⟩⟩
  have hW_symm : ∀ i (x : Point) (ζ : ℂ), ζ ≠ 0 →
      ((x, ζ) ∈ W_cov false i ↔ (x, ζ⁻¹) ∈ W_cov true i) := by
    intro i x ζ hζ
    constructor
    · rintro ⟨hx, ⟨hlt, hi⟩ | ⟨hgt, hi⟩⟩
      · exact ⟨hx, Or.inr ⟨biq_lt_norm_inv hζ hlt, by simpa [inv_inv] using hi⟩⟩
      · exact ⟨hx, Or.inl ⟨biq_norm_inv_lt hgt, by simpa using hi⟩⟩
    · rintro ⟨hx, ⟨hlt, hi⟩ | ⟨hgt, hi⟩⟩
      · exact ⟨hx, Or.inr ⟨by
          have h1 := biq_lt_norm_inv (inv_ne_zero hζ) hlt
          rwa [inv_inv] at h1, by simpa using hi⟩⟩
      · exact ⟨hx, Or.inl ⟨by
          have h1 := biq_norm_inv_lt hgt
          rwa [inv_inv] at h1, by simpa [inv_inv] using hi⟩⟩
  have hW_cov0 : ∀ (s : Bool) (ζ : ℂ), ∃ i, ((0 : Point), ζ) ∈ W_cov s i := by
    intro s ζ
    by_cases hlt : ‖ζ‖ < (7 / 2 : ℝ)
    · have hζ_b4 : ζ ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
      obtain ⟨i, hi⟩ := hF_hol s (0, ζ) (mem_ball_self hr₁_pos) hζ_b4
      exact ⟨i, mem_ball_self hr₁_pos, Or.inl ⟨hlt, hi.1.self_of_nhds⟩⟩
    · have hgt : (2 / 7 : ℝ) < ‖ζ‖ := by linarith
      have hinv_b4 : ζ⁻¹ ∈ ball (0 : ℂ) 4 := by
        rw [mem_ball_zero_iff]; linarith [biq_norm_inv_lt hgt]
      obtain ⟨i, hi⟩ := hF_hol (!s) (0, ζ⁻¹) (mem_ball_self hr₁_pos) hinv_b4
      exact ⟨i, mem_ball_self hr₁_pos, Or.inr ⟨hgt, hi.1.self_of_nhds⟩⟩
  let c_coc : Bool → ι → ι → Point × ℂ → ℂ := fun s i j p =>
    if ‖p.2‖ < (7 / 2 : ℝ) then
      (k_inc s i p)⁻¹ ^ 6 * β i j (atlasCoord φ (F_inc s p) i)
    else
      p.2 ^ (-6 : ℤ) *
        ((k_inc (!s) i (p.1, p.2⁻¹))⁻¹ ^ 6 * β i j (atlasCoord φ (F_inc (!s) (p.1, p.2⁻¹)) i))
  have hc_branch_eq : ∀ (s : Bool) (i j : ι) (p : Point × ℂ),
      p.1 ∈ ball (0 : Point) r₁ → (2 / 7 : ℝ) < ‖p.2‖ → ‖p.2‖ < (7 / 2 : ℝ) →
      AtlasInChart O (F_inc s p) i →
      (k_inc s i p)⁻¹ ^ 6 * β i j (atlasCoord φ (F_inc s p) i) =
        p.2 ^ (-6 : ℤ) *
          ((k_inc (!s) i (p.1, p.2⁻¹))⁻¹ ^ 6 * β i j (atlasCoord φ (F_inc (!s) (p.1, p.2⁻¹)) i)) := by
    intro s i j p hp1 hgt hlt hi
    have hsame := hF_swap_same s p hp1 hgt hlt
    have hcoord := (biq_atlasSame_inChart hAtlas hsame hi).2
    have hk := hk_swap s i p hp1 hgt hlt hi
    rw [← hcoord, hk, mul_inv, mul_pow, mul_assoc]
    congr 1
    simp [zpow_neg, inv_pow]
  have hc_eq_gt : ∀ (s : Bool) (i j : ι) (p : Point × ℂ),
      p ∈ W_cov s i → (2 / 7 : ℝ) < ‖p.2‖ →
      c_coc s i j p = p.2 ^ (-6 : ℤ) *
        ((k_inc (!s) i (p.1, p.2⁻¹))⁻¹ ^ 6 * β i j (atlasCoord φ (F_inc (!s) (p.1, p.2⁻¹)) i)) := by
    intro s i j p hp hgt
    dsimp only [c_coc]
    split_ifs with hlt
    · exact hc_branch_eq s i j p hp.1 hgt hlt (hW_lt hp hlt)
    · rfl
  have hk_inc_diff_ne : ∀ (s : Bool) (i : ι) (p : Point × ℂ),
      p.1 ∈ ball (0 : Point) r₁ → p.2 ∈ ball (0 : ℂ) 4 → AtlasInChart O (F_inc s p) i →
      DifferentiableAt ℂ (k_inc s i) p ∧ k_inc s i p ≠ 0 := by
    intro s i p hp1 hp2 hi
    have hμ_diff : DifferentiableAt ℂ (fun q : Point × ℂ => spinMobiusMult (B q.1) s q.2) p :=
      ((hLift_an s).1 p ⟨hp1, hp2⟩).differentiableAt
    have hμ_ne : spinMobiusMult (B p.1) s p.2 ≠ 0 := (hLift_laws s p hp1 hp2).2.1
    have hΦ_diff : DifferentiableAt ℂ (spinIncidenceLift χ B s) p :=
      ((hLift_an s).2.2 p ⟨hp1, hp2⟩).differentiableAt
    obtain ⟨j, hj⟩ := hHolW s (spinIncidenceLift χ B s p) ⟨hχ_in_rW p.1 hp1, Set.mem_univ _⟩
    have hhol_i := biq_isAtlasHolAt_change_chart hAtlas hj hi
    have hdom_mem : {q : Point × ℂ | q.1 ∈ ball (0 : MPt) r_W ∧ AtlasInChart O (ℓ q.1 s q.2) i} ∈
        𝓝 (spinIncidenceLift χ B s p) := by
      have h1 : ∀ᶠ q : Point × ℂ in 𝓝 (spinIncidenceLift χ B s p), q.1 ∈ ball (0 : MPt) r_W :=
        continuousAt_fst.eventually (isOpen_ball.mem_nhds (hχ_in_rW p.1 hp1))
      exact Filter.inter_mem h1 hhol_i.1
    have hkW_at : DifferentiableAt ℂ (fun q : Point × ℂ => k_W q.1 s q.2 i)
        (spinIncidenceLift χ B s p) :=
      (hkW_diff s i).differentiableAt hdom_mem
    have hkW_ne : k_W (χ p.1) s (spinMobius (B p.1) s p.2) i ≠ 0 :=
      (hAtW (χ p.1) (hχ_in_rW p.1 hp1)).2.2.1.2.2.2.1 s _ i hi
    exact ⟨hμ_diff.mul (hkW_at.comp p hΦ_diff), mul_ne_zero hμ_ne hkW_ne⟩
  have hbranch_diff : ∀ (s : Bool) (i j : ι) (p : Point × ℂ),
      p.1 ∈ ball (0 : Point) r₁ → p.2 ∈ ball (0 : ℂ) 4 →
      AtlasInChart O (F_inc s p) i → AtlasInChart O (F_inc s p) j →
      DifferentiableAt ℂ (fun q => (k_inc s i q)⁻¹ ^ 6 * β i j (atlasCoord φ (F_inc s q) i)) p := by
    intro s i j p hp1 hp2 hi hj
    have hk := hk_inc_diff_ne s i p hp1 hp2 hi
    obtain ⟨k0, hk0⟩ := hF_hol s p hp1 hp2
    have hFi := biq_isAtlasHolAt_change_chart hAtlas hk0 hi
    have hOij : atlasCoord φ (F_inc s p) i ∈ O i j := (biq_atlasInChart_transition hAtlas hi hj).1
    have hβ_at : DifferentiableAt ℂ (β i j) (atlasCoord φ (F_inc s p) i) :=
      (hβW_diff i j).differentiableAt ((hAtlas.2.1 i j).1.mem_nhds hOij)
    have hkinv : DifferentiableAt ℂ (fun q => (k_inc s i q)⁻¹) p := hk.1.inv hk.2
    exact (biq_diffAt_pow6 hkinv).mul (hβ_at.comp p hFi.2)
  have hc_diff : ∀ s i j, DifferentiableOn ℂ (c_coc s i j) (W_cov s i ∩ W_cov s j) := by
    intro s i j p ⟨hpi, hpj⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hlt : ‖p.2‖ < (7 / 2 : ℝ)
    · have hp_b4 : p.2 ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
      have hd := hbranch_diff s i j p hpi.1 hp_b4 (hW_lt hpi hlt) (hW_lt hpj hlt)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_snd.norm).eventually (isOpen_Iio.mem_nhds hlt)] with q hq
      simp only [c_coc, hq, ↓reduceIte]
    · have hgt : (2 / 7 : ℝ) < ‖p.2‖ := by linarith
      have hpne : p.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have hinv_b4 : p.2⁻¹ ∈ ball (0 : ℂ) 4 := by
        rw [mem_ball_zero_iff]; linarith [biq_norm_inv_lt hgt]
      have hd0 := hbranch_diff (!s) i j (p.1, p.2⁻¹) hpi.1 hinv_b4
        (hW_gt hpi hgt) (hW_gt hpj hgt)
      have hsw_diff : DifferentiableAt ℂ (fun q : Point × ℂ => (q.1, q.2⁻¹)) p :=
        differentiableAt_fst.prodMk (differentiableAt_snd.inv hpne)
      have hzpow : DifferentiableAt ℂ (fun q : Point × ℂ => q.2 ^ (-6 : ℤ)) p := by
        have heq : (fun q : Point × ℂ => q.2 ^ (-6 : ℤ)) = fun q => (q.2⁻¹) ^ (6 : ℕ) := by
          funext q; simp [zpow_neg, inv_pow]
        rw [heq]
        have hsnd : DifferentiableAt ℂ (fun q : Point × ℂ => q.2) p := differentiableAt_snd
        have hinv : DifferentiableAt ℂ (fun q : Point × ℂ => q.2⁻¹) p := hsnd.inv hpne
        exact biq_diffAt_pow6 hinv
      have hd := hzpow.mul (hd0.comp p hsw_diff)
      refine hd.congr_of_eventuallyEq ?_
      have hopen : W_cov s i ∈ 𝓝 p := (hW_open s i).mem_nhds hpi
      have hgt_nhds : ∀ᶠ q : Point × ℂ in 𝓝 p, (2 / 7 : ℝ) < ‖q.2‖ :=
        (continuousAt_snd.norm).eventually (isOpen_Ioi.mem_nhds hgt)
      filter_upwards [hopen, hgt_nhds] with q hqi hqgt
      exact hc_eq_gt s i j q hqi hqgt
  have hc_coc : ∀ s i j l, ∀ p ∈ W_cov s i ∩ W_cov s j ∩ W_cov s l,
      c_coc s i j p + c_coc s j l p = c_coc s i l p := by
    intro s i j l p ⟨⟨hpi, hpj⟩, hpl⟩
    have hstep : ∀ (t : Bool) (q : Point × ℂ), q.1 ∈ ball (0 : Point) r₁ →
        AtlasInChart O (F_inc t q) i → AtlasInChart O (F_inc t q) j →
        AtlasInChart O (F_inc t q) l →
        (k_inc t i q)⁻¹ ^ 6 * β i j (atlasCoord φ (F_inc t q) i) +
          (k_inc t j q)⁻¹ ^ 6 * β j l (atlasCoord φ (F_inc t q) j) =
        (k_inc t i q)⁻¹ ^ 6 * β i l (atlasCoord φ (F_inc t q) i) := by
      intro t q hq1 hi hj hl
      have hij := biq_atlasInChart_transition hAtlas hi hj
      have hjl := biq_atlasInChart_transition hAtlas hj hl
      have hβ3 := hβW_coc i j l (atlasCoord φ (F_inc t q) i) hij.1 (by rw [hij.2]; exact hjl.1)
      rw [hij.2] at hβ3
      have hkj := (hAtW (χ q.1) (hχ_in_rW q.1 hq1)).2.2.1.2.1 t _ i j hi hj
      have hk_tr : k_inc t j q = (lam i j (atlasCoord φ (F_inc t q) i))⁻¹ * k_inc t i q := by
        dsimp only [k_inc]; rw [hkj]; ring
      have hk_inv : (k_inc t j q)⁻¹ ^ 6 =
          lam i j (atlasCoord φ (F_inc t q) i) ^ 6 * (k_inc t i q)⁻¹ ^ 6 := by
        rw [hk_tr, mul_inv, inv_inv, mul_pow]
      rw [hβ3, hk_inv]
      ring
    by_cases hlt : ‖p.2‖ < (7 / 2 : ℝ)
    · dsimp only [c_coc]; split_ifs
      exact hstep s p hpi.1 (hW_lt hpi hlt) (hW_lt hpj hlt) (hW_lt hpl hlt)
    · have hgt : (2 / 7 : ℝ) < ‖p.2‖ := by linarith
      dsimp only [c_coc]; split_ifs
      rw [← mul_add, hstep (!s) (p.1, p.2⁻¹) hpi.1 (hW_gt hpi hgt) (hW_gt hpj hgt) (hW_gt hpl hgt)]
  have hc_swap : ∀ i j (x : Point) (ζ : ℂ), ζ ≠ 0 →
      (x, ζ) ∈ W_cov false i → (x, ζ) ∈ W_cov false j →
      c_coc false i j (x, ζ) = ζ ^ (-6 : ℤ) * c_coc true i j (x, ζ⁻¹) := by
    intro i j x ζ hζ hpi _
    have hpi_t : (x, ζ⁻¹) ∈ W_cov true i := (hW_symm i x ζ hζ).1 hpi
    by_cases hlt : ‖ζ‖ < (7 / 2 : ℝ)
    · have hgt_inv : (2 / 7 : ℝ) < ‖ζ⁻¹‖ := biq_lt_norm_inv hζ hlt
      rw [hc_eq_gt true i j (x, ζ⁻¹) hpi_t hgt_inv]
      dsimp only [c_coc]
      split_ifs
      simp only [Bool.not_true, inv_inv]
      rw [← mul_assoc]
      have hmul1 : ζ ^ (-6 : ℤ) * (ζ⁻¹) ^ (-6 : ℤ) = 1 := by
        simp [zpow_neg, inv_pow, inv_mul_cancel₀ (pow_ne_zero 6 hζ)]
      rw [hmul1, one_mul]
    · have hgt : (2 / 7 : ℝ) < ‖ζ‖ := by linarith
      have hlt_inv : ‖ζ⁻¹‖ < (7 / 2 : ℝ) := biq_norm_inv_lt hgt
      dsimp only [c_coc]
      split_ifs
      rfl
  obtain ⟨r_c, _, b_cous, hr_c_pos, _, _, hb_cous_diff, hb_cous_eq, _⟩ :=
    hCousin Point ι (-6 : ℤ) W_cov c_coc (0 : Point) hW_open hW_symm hW_cov0 hc_diff hc_coc hc_swap
      (3 : ℝ) (by norm_num)
  -- Step 5: Build the separated short alpha-leaf quotient `Z(h)` with `R₀ ≤ min R_int (min r₁ r_c)`
  have hAlphaInt_h := hAlphaInt Λ h ρ E_q hhNorm hEqRad hNegWeyl0
  obtain ⟨R_int, hR_int_pos, hR_int_le_ρ, hAlphaInt_parent⟩ := hAlphaInt_h.2.2.2.2.2
  let ρ' : ℝ := min R_int (min r₁ r_c)
  have hρ'_pos : 0 < ρ' := lt_min hR_int_pos (lt_min hr₁_pos hr_c_pos)
  have hρ'_le_Rint : ρ' ≤ R_int := min_le_left _ _
  have hρ'_le_ρ : ρ' ≤ ρ := le_trans hρ'_le_Rint hR_int_le_ρ
  have hρ'_le_r₁ : ρ' ≤ r₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ'_le_rc : ρ' ≤ r_c := le_trans (min_le_right _ _) (min_le_right _ _)
  have hhNorm' : IsMarkedNormalEinsteinOn Λ h ρ' := biq_shrink_normal hhNorm hρ'_pos hρ'_le_ρ
  have hEqRad' : IsRadialFrameOn h ρ' E_q := biq_shrink_radial hEqRad hρ'_le_ρ
  have hNegWeyl0' : ∀ x ∈ ball (0 : Point) ρ', ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ h E_q x A B C D = 0 :=
    fun x hx => hNegWeyl0 x (Metric.ball_subset_ball hρ'_le_ρ hx)
  obtain ⟨R₀, r, U_q, O_q, φ_q, Ψ_q, H_q, Γ_q, ℓ_q, _, _, _, _, _,
    hR₀_pos, hR₀_le_ρ', hSLQ, _, hOrdCore, hPhysCore⟩ :=
    hQuotCore Λ h ρ' E_q hhNorm' hEqRad' hNegWeyl0'
  have hR₀_le_ρ : R₀ ≤ ρ := le_trans hR₀_le_ρ' hρ'_le_ρ
  have hR₀_le_Rint : R₀ ≤ R_int := le_trans hR₀_le_ρ' hρ'_le_Rint
  have hR₀_le_r₁ : R₀ ≤ r₁ := le_trans hR₀_le_ρ' hρ'_le_r₁
  have hR₀_le_rc : R₀ ≤ r_c := le_trans hR₀_le_ρ' hρ'_le_rc
  have hΛ_h : Λ = markScalarCurvature h / 4 := ((hOrdBE.2.1 hOrdCore).2 h hPhysCore).2.1
  have hParent_R₀ : ∀ (a : Bool) (p : Point × ℂ), p.1 ∈ ball (0 : Point) R₀ → p.2 ∈ ball (0 : ℂ) 4 →
      (alphaFreeMinor E_q a p).det ≠ 0 ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaFieldNorm h E_q a A) p ∧
        alphaFree a (alphaFieldNorm h E_q a A p).1 = Pi.single A 1) ∧
      VectorField.lieBracket ℂ (alphaFieldNorm h E_q a 0) (alphaFieldNorm h E_q a 1) p = 0 ∧
      (∀ A : SpinIndex, AnalyticAt ℂ (alphaRelConn h E_q a A) p) ∧
      fderiv ℂ (alphaRelConn h E_q a 1) p (alphaFieldNorm h E_q a 0 p) =
        fderiv ℂ (alphaRelConn h E_q a 0) p (alphaFieldNorm h E_q a 1 p) := by
    intro a p hp1 hp2
    have hP := hAlphaInt_parent a p (Metric.ball_subset_ball hR₀_le_Rint hp1) hp2
    exact ⟨hP.1, fun A => ⟨(hP.2.1 A).1, (hP.2.1 A).2.1⟩, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
  -- Descend `(tFactor, lam_q, aK_q, τ_q)` and universal calibration `(κ_q, u₀)` on `Z(h)`
  obtain ⟨tFactor, lam_q, aK_q, τ_q, htF_diff, htF_base, hLamQ, hLamQ_sl,
    hτQ_diff, hτQ_tr, hτQ_desc, hAKQ_diff, hAKQ_tr, hAKQ_desc⟩ :=
    hFormDesc Λ h ρ' E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q hhNorm' hEqRad' hNegWeyl0'
      hR₀_pos hR₀_le_ρ'
      (fun a p hp1 hp2 =>
        let hP := hAlphaInt_parent a p (Metric.ball_subset_ball hR₀_le_Rint hp1) hp2
        ⟨hP.1, hP.2.1, hP.2.2.2.1, hP.2.2.2.2⟩)
      hSLQ
  have hUniv := hUnivCal Λ h ρ' E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q aK_q τ_q
    hhNorm' hEqRad' hR₀_pos hR₀_le_ρ' hSLQ htF_diff htF_base hLamQ hLamQ_sl
    hτQ_tr hτQ_desc hAKQ_tr hAKQ_desc
  have hr_pos : 0 < r := hSLQ.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  obtain ⟨Ex₀, m₀, κ_q, u₀, hEx₀_eq, _, hm₀_eq, _, _, _, _, hMarkQ₀, hCalQ₀, hRootQ₀⟩ :=
    hUniv (0 : MPt) (by simpa using hr_pos)
  have hm₀_is_ℓq : m₀ = ℓ_q := by
    funext y a ζ
    rw [hm₀_eq y a ζ, hEx₀_eq y, hEqRad.1, Matrix.one_mulVec, zero_add]
  rw [hm₀_is_ℓq] at hMarkQ₀ hCalQ₀ hRootQ₀
  have hPhysQ : IsOrdinaryPhysicalScale O_q φ_q ℓ_q lam_q aK_q τ_q h := by
    refine ⟨fun i j => (hhNorm.2.2 0 (mem_ball_self hhNorm.1)).1 i j, ?_⟩
    have hL2_open : IsOpen {x : MPt | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} :=
      isOpen_Iio.preimage ((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).norm)
    have hL2_nhds : {x : MPt | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} ∈ 𝓝 (0 : MPt) :=
      hL2_open.mem_nhds (by simpa using hr_pos)
    refine Filter.mem_of_superset hL2_nhds fun x hx => ?_
    obtain ⟨Ex, m, k, u, _, _, _, hOrth, hHol, hSame, hEmb, hMark, hCal, hRoot⟩ := hUniv x hx
    exact ⟨Ex, m, k, u, hOrth, hHol, hSame, hEmb, hMark, hCal, hRoot⟩
  have hLabelQ : IsOrdinaryLabel O_q φ_q ℓ_q lam_q aK_q τ_q Λ := ⟨h, hPhysQ, hΛ_h⟩
  -- Step 6: Run Card 3 (`T_7_1_ordinary_quotient_background_iso`) to obtain the calibrated
  -- background biholomorphism `Z(h) → W`
  obtain ⟨V'_q, V_w, f'_q, f_w, E'_cal, s_sign, hs_sq, hf'_eq, hE'_eq,
    hV'_nbhd, hV_nbhd, hf'_map_U, hf'_map_V', hf_map_V, hInv1, hInv2, hLines_q, hCentral_q,
    hE'_diff, hE'_tr, hE'_pres, hE'_κ⟩ :=
    hQuotIso hAtlas hLamW hAKW_diff hτW_diff hr_W hHolW
      (fun x hx => (hEW_ortho x hx).1.ne_zero)
      (fun x hx => ⟨(hAtW x hx).1, (hAtW x hx).2.2.1⟩)
      hkW0 hkW_diff
      (fun a p i hp1 hi =>
        let hP := hPullW a p i hp1 hi
        ⟨hP.1, hP.2.2.1, hP.2.2.2⟩)
      hr₁_pos
      (fun x hx => biq_ortho_det_ne_zero (hEqRad.2 x (Metric.ball_subset_ball (le_trans hr₁_le_ρ₀ hρ₀_le_ρ) hx)).2.1)
      hχ_an hχ0 hχ_in_rW hA0 hB0 hAB_eq hLift_an
      (fun a p hp1 hp2 =>
        let hL := hLift_laws a p hp1 hp2
        ⟨hL.2.1, hL.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1⟩)
      hLift_swap hR₀_pos hR₀_le_r₁ hSLQ htF_diff htF_base hLamQ hLamQ_sl hτQ_desc hAKQ_desc
      (fun a z hz => (hAKQ_diff a).2 z hz) hCalQ₀
  -- Step 7: Construct the two-chart pulled-back cocycle `β_pulled` on `Z(h)` and verify
  -- chart-independence, holomorphy, triple-overlap cocycle, and `OrdinaryComparable`
  have hsec_snd : ∀ (a : Bool) (z : Fin 3 → ℂ), (alphaSection a z).2 = z 2 := fun a z => by
    cases a <;> rfl
  have hF_sec : ∀ (a : Bool) (z : Fin 3 → ℂ), F_inc a (alphaSection a z) = f'_q (a, z) :=
    fun a z => by dsimp only [F_inc]; rw [hsec_snd a z, hf'_eq a z]
  let B_co : Bool → ι → (Fin 3 → ℂ) → ℂ := fun a i z => -b_cous a i (alphaSection a z)
  have hSec_in_W : ∀ (a : Bool) (i : ι) (z : Fin 3 → ℂ), z ∈ U_q a →
      AtlasInChart O (f'_q (a, z)) i →
      alphaSection a z ∈ W_cov a i ∩ (ball (0 : Point) r_c ×ˢ ball (0 : ℂ) 3) := by
    intro a i z hz hi
    obtain ⟨rH, _, hrH_le, hHSpec⟩ := hSLQ.2.2.2.2.2.2.1
    have hsec := (hHSpec a).2.1 z hz
    have h1 : (alphaSection a z).1 ∈ ball (0 : Point) R₀ := Metric.ball_subset_ball hrH_le hsec.1
    have h2 : ‖(alphaSection a z).2‖ < 2 := by simpa [mem_ball_zero_iff] using hsec.2
    refine ⟨⟨Metric.ball_subset_ball hR₀_le_r₁ h1, Or.inl ⟨by linarith, by rw [hF_sec]; exact hi⟩⟩,
      Metric.ball_subset_ball hR₀_le_rc h1, ?_⟩
    rw [mem_ball_zero_iff]; linarith
  have hBco_diff : ∀ (a : Bool) (i : ι),
      DifferentiableOn ℂ (fun z => B_co a i z) {z | z ∈ U_q a ∧ AtlasInChart O (f'_q (a, z)) i} := by
    intro a i z ⟨hz, hi⟩
    have hmem := hSec_in_W a i z hz hi
    have hopen : IsOpen (W_cov a i ∩ (ball (0 : Point) r_c ×ˢ ball (0 : ℂ) 3)) :=
      (hW_open a i).inter (isOpen_ball.prod isOpen_ball)
    have hb_at : DifferentiableAt ℂ (b_cous a i) (alphaSection a z) :=
      (hb_cous_diff a i).differentiableAt (hopen.mem_nhds hmem)
    have hproj : ∀ k : Fin 3, DifferentiableAt ℂ (fun w : Fin 3 → ℂ => w k) z := fun k =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).differentiableAt
    have hsec_diff : DifferentiableAt ℂ (alphaSection a) z := by
      cases a
      · refine (differentiableAt_pi.2 fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
        fin_cases i₁ <;> fin_cases i₂
        · exact hproj 0
        · exact differentiableAt_const _
        · exact hproj 1
        · exact differentiableAt_const _
      · refine (differentiableAt_pi.2 fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
        fin_cases i₁ <;> fin_cases i₂
        · exact differentiableAt_const _
        · exact hproj 0
        · exact differentiableAt_const _
        · exact hproj 1
    exact (hb_at.comp z hsec_diff).neg.differentiableWithinAt
  have hE'_pow6 : ∀ (a : Bool) (i : ι) (z : Fin 3 → ℂ),
      E'_cal a i z ^ 6 = (k_inc a i (alphaSection a z))⁻¹ ^ 6 := by
    intro a i z
    rw [hE'_eq a i z, mul_pow]
    have hs6 : s_sign ^ 6 = 1 := by
      calc s_sign ^ 6 = (s_sign ^ 2) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hs_sq]
      _ = 1 := by ring
    rw [hs6, one_mul]
    dsimp only [k_inc]
    rw [hsec_snd a z]
  have hf'_self_in : ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ U_q a →
      AtlasInChart O (f'_q (a, z)) (f'_q (a, z)).1 := by
    intro a z hz
    obtain ⟨j, hj⟩ := hf'_map_U.2 (a, z) hz
    exact (biq_atlasInChart_self hAtlas hj.1.self_of_nhds).1
  let β_expr : Bool → Bool → ι → ι → (Fin 3 → ℂ) → ℂ := fun a b i j z =>
    E'_cal a i z ^ 6 * β i j (atlasCoord φ (f'_q (a, z)) i) +
      lam_q a b z ^ 6 * B_co b j (φ_q a b z) - B_co a i z
  let β_pulled : Bool → Bool → (Fin 3 → ℂ) → ℂ := fun a b z =>
    β_expr a b (f'_q (a, z)).1 (f'_q (b, φ_q a b z)).1 z
  have hβ_indep : ∀ (a b : Bool) (i i' j j' : ι) (z : Fin 3 → ℂ), z ∈ O_q a b →
      AtlasInChart O (f'_q (a, z)) i → AtlasInChart O (f'_q (a, z)) i' →
      AtlasInChart O (f'_q (b, φ_q a b z)) j → AtlasInChart O (f'_q (b, φ_q a b z)) j' →
      β_expr a b i j z = β_expr a b i' j' z := by
    intro a b i i' j j' z hz hi hi' hj hj'
    have hza : z ∈ U_q a := (hAtlasQ.2.1 a b).2 hz
    have hzb : φ_q a b z ∈ U_q b := (hAtlasQ.2.1 b a).2 (hAtlasQ.2.2.2.2.1 a b hz)
    have hsame_q : AtlasSame O_q φ_q (a, z) (b, φ_q a b z) := ⟨hz, rfl⟩
    have hsame_f : AtlasSame O φ (f'_q (a, z)) (f'_q (b, φ_q a b z)) :=
      hf'_map_U.1 (a, z) (b, φ_q a b z) hza hzb hsame_q
    have hfa_j := biq_atlasSame_inChart hAtlas (biq_atlasSame_symm hAtlas hsame_f) hj
    have hfa_j' := biq_atlasSame_inChart hAtlas (biq_atlasSame_symm hAtlas hsame_f) hj'
    -- First change `j` to `j'`
    have hstep_j : β_expr a b i j z = β_expr a b i j' z := by
      have hij := biq_atlasInChart_transition hAtlas hi hfa_j.1
      have hjj' := biq_atlasInChart_transition hAtlas hfa_j.1 hfa_j'.1
      have hβ3 := hβW_coc i j j' (atlasCoord φ (f'_q (a, z)) i) hij.1
        (by rw [hij.2]; exact hjj'.1)
      rw [hij.2, hfa_j.2] at hβ3
      have hE_tr := hE'_tr a b i j z (φ_q a b z) hza hzb hsame_q hi hj
      have hEb_c : E'_cal b j (φ_q a b z) ^ 6 * β j j' (atlasCoord φ (f'_q (b, φ_q a b z)) j) =
          b_cous b j' (alphaSection b (φ_q a b z)) - b_cous b j (alphaSection b (φ_q a b z)) := by
        have hmem_j := hSec_in_W b j (φ_q a b z) hzb hj
        have hmem_j' := hSec_in_W b j' (φ_q a b z) hzb hj'
        have hceq := hb_cous_eq b j j' (alphaSection b (φ_q a b z))
          ⟨⟨hmem_j.1, hmem_j'.1⟩, hmem_j.2⟩
        have hlt : ‖(alphaSection b (φ_q a b z)).2‖ < (7 / 2 : ℝ) := by
          have h3 : ‖(alphaSection b (φ_q a b z)).2‖ < 3 := by
            simpa [mem_ball_zero_iff] using hmem_j.2.2
          linarith
        dsimp only [c_coc] at hceq
        split_ifs at hceq
        rw [hF_sec b (φ_q a b z)] at hceq
        rw [hE'_pow6 b j (φ_q a b z)]
        exact hceq
      have hpow : (E'_cal b j (φ_q a b z) * lam_q a b z) ^ 6 =
          (lam i j (atlasCoord φ (f'_q (a, z)) i) * E'_cal a i z) ^ 6 :=
        congrArg (fun x => x ^ 6) hE_tr
      dsimp only [β_expr, B_co]
      linear_combination -(E'_cal a i z ^ 6 * hβ3) +
        (β j j' (atlasCoord φ (f'_q (b, φ_q a b z)) j) * hpow) -
        lam_q a b z ^ 6 * hEb_c
    -- Next change `i` to `i'`
    have hstep_i : β_expr a b i j' z = β_expr a b i' j' z := by
      have hii' := biq_atlasInChart_transition hAtlas hi hi'
      have hi'j' := biq_atlasInChart_transition hAtlas hi' hfa_j'.1
      have hβ3 := hβW_coc i i' j' (atlasCoord φ (f'_q (a, z)) i) hii'.1
        (by rw [hii'.2]; exact hi'j'.1)
      rw [hii'.2] at hβ3
      have hE_tr := hE'_tr a a i i' z z hza hza (biq_atlasSame_refl hAtlasQ hza) hi hi'
      rw [biq_lam_self hAtlasQ hLamQ hza, mul_one] at hE_tr
      have hEa_c : E'_cal a i z ^ 6 * β i i' (atlasCoord φ (f'_q (a, z)) i) =
          b_cous a i' (alphaSection a z) - b_cous a i (alphaSection a z) := by
        have hmem_i := hSec_in_W a i z hza hi
        have hmem_i' := hSec_in_W a i' z hza hi'
        have hceq := hb_cous_eq a i i' (alphaSection a z)
          ⟨⟨hmem_i.1, hmem_i'.1⟩, hmem_i.2⟩
        have hlt : ‖(alphaSection a z).2‖ < (7 / 2 : ℝ) := by
          have h3 : ‖(alphaSection a z).2‖ < 3 := by
            simpa [mem_ball_zero_iff] using hmem_i.2.2
          linarith
        dsimp only [c_coc] at hceq
        split_ifs at hceq
        rw [hF_sec a z] at hceq
        rw [hE'_pow6 a i z]
        exact hceq
      have hpow : E'_cal a i' z ^ 6 =
          (lam i i' (atlasCoord φ (f'_q (a, z)) i) * E'_cal a i z) ^ 6 :=
        congrArg (fun x => x ^ 6) hE_tr
      dsimp only [β_expr, B_co]
      linear_combination E'_cal a i z ^ 6 * hβ3 -
        (β i' j' (atlasCoord φ (f'_q (a, z)) i') * hpow) + hEa_c
    exact hstep_j.trans hstep_i
  have hβ_pulled_eq : ∀ (a b : Bool) (i j : ι) (z : Fin 3 → ℂ), z ∈ O_q a b →
      AtlasInChart O (f'_q (a, z)) i → AtlasInChart O (f'_q (b, φ_q a b z)) j →
      β_pulled a b z = β_expr a b i j z := by
    intro a b i j z hz hi hj
    have hza : z ∈ U_q a := (hAtlasQ.2.1 a b).2 hz
    have hzb : φ_q a b z ∈ U_q b := (hAtlasQ.2.1 b a).2 (hAtlasQ.2.2.2.2.1 a b hz)
    exact hβ_indep a b (f'_q (a, z)).1 i (f'_q (b, φ_q a b z)).1 j z hz
      (hf'_self_in a z hza) hi (hf'_self_in b (φ_q a b z) hzb) hj
  have hβ_pulled_diff : ∀ a b, DifferentiableOn ℂ (β_pulled a b) (O_q a b) := by
    intro a b z₀ hz₀
    refine DifferentiableAt.differentiableWithinAt ?_
    have hz₀a : z₀ ∈ U_q a := (hAtlasQ.2.1 a b).2 hz₀
    have hz₀b : φ_q a b z₀ ∈ U_q b := (hAtlasQ.2.1 b a).2 (hAtlasQ.2.2.2.2.1 a b hz₀)
    let i : ι := (f'_q (a, z₀)).1
    let j : ι := (f'_q (b, φ_q a b z₀)).1
    have hi₀ : AtlasInChart O (f'_q (a, z₀)) i := hf'_self_in a z₀ hz₀a
    have hj₀ : AtlasInChart O (f'_q (b, φ_q a b z₀)) j := hf'_self_in b (φ_q a b z₀) hz₀b
    obtain ⟨k1, hk1⟩ := hf'_map_U.2 (a, z₀) hz₀a
    have hfa_i := biq_isAtlasHolAt_change_chart hAtlas hk1 hi₀
    obtain ⟨k2, hk2⟩ := hf'_map_U.2 (b, φ_q a b z₀) hz₀b
    have hfb_j := biq_isAtlasHolAt_change_chart hAtlas hk2 hj₀
    have hφ_at : DifferentiableAt ℂ (φ_q a b) z₀ :=
      (hAtlasQ.2.2.2.1 a b).differentiableAt ((hAtlasQ.2.1 a b).1.mem_nhds hz₀)
    have hfb_comp_in : ∀ᶠ z in 𝓝 z₀, AtlasInChart O (f'_q (b, φ_q a b z)) j :=
      hφ_at.continuousAt.eventually hfb_j.1
    have hsame0 : AtlasSame O φ (f'_q (a, z₀)) (f'_q (b, φ_q a b z₀)) :=
      hf'_map_U.1 (a, z₀) (b, φ_q a b z₀) hz₀a hz₀b ⟨hz₀, rfl⟩
    have hOij : atlasCoord φ (f'_q (a, z₀)) i ∈ O i j :=
      (biq_atlasInChart_transition hAtlas hi₀
        (biq_atlasSame_inChart hAtlas (biq_atlasSame_symm hAtlas hsame0) hj₀).1).1
    have hE_at : DifferentiableAt ℂ (fun z => E'_cal a i z) z₀ :=
      (hE'_diff a i).differentiableAt (Filter.inter_mem ((hAtlasQ.1 a).mem_nhds hz₀a) hfa_i.1)
    have hβ_at : DifferentiableAt ℂ (β i j) (atlasCoord φ (f'_q (a, z₀)) i) :=
      (hβW_diff i j).differentiableAt ((hAtlas.2.1 i j).1.mem_nhds hOij)
    have hlam_at : DifferentiableAt ℂ (lam_q a b) z₀ :=
      (hLamQ.1 a b).differentiableAt ((hAtlasQ.2.1 a b).1.mem_nhds hz₀)
    have hBa_at : DifferentiableAt ℂ (fun z => B_co a i z) z₀ :=
      (hBco_diff a i).differentiableAt (Filter.inter_mem ((hAtlasQ.1 a).mem_nhds hz₀a) hfa_i.1)
    have hBb_at : DifferentiableAt ℂ (fun z => B_co b j z) (φ_q a b z₀) :=
      (hBco_diff b j).differentiableAt (Filter.inter_mem ((hAtlasQ.1 b).mem_nhds hz₀b) hfb_j.1)
    have hexpr_diff : DifferentiableAt ℂ (β_expr a b i j) z₀ :=
      (((biq_diffAt_pow6 hE_at).mul (hβ_at.comp z₀ hfa_i.2)).add
        ((biq_diffAt_pow6 hlam_at).mul (hBb_at.comp z₀ hφ_at))).sub hBa_at
    refine hexpr_diff.congr_of_eventuallyEq ?_
    filter_upwards [(hAtlasQ.2.1 a b).1.mem_nhds hz₀, hfa_i.1, hfb_comp_in] with z hz hi hj
    exact hβ_pulled_eq a b i j z hz hi hj
  have hβ_pulled_coc : ∀ a b c, ∀ z ∈ O_q a b, φ_q a b z ∈ O_q b c →
      β_pulled a c z = β_pulled a b z + lam_q a b z ^ 6 * β_pulled b c (φ_q a b z) := by
    intro a b c z hab hbc
    have htr := hAtlasQ.2.2.2.2.2.2.1 a b c z hab hbc
    have hza : z ∈ U_q a := (hAtlasQ.2.1 a b).2 hab
    have hzb : φ_q a b z ∈ U_q b := (hAtlasQ.2.1 b c).2 hbc
    have hzc : φ_q a c z ∈ U_q c := (hAtlasQ.2.1 c a).2 (hAtlasQ.2.2.2.2.1 a c htr.1)
    let i : ι := (f'_q (a, z)).1
    have hi_a : AtlasInChart O (f'_q (a, z)) i := hf'_self_in a z hza
    have hi_b : AtlasInChart O (f'_q (b, φ_q a b z)) i :=
      (biq_atlasSame_inChart hAtlas (hf'_map_U.1 (a, z) (b, φ_q a b z) hza hzb ⟨hab, rfl⟩) hi_a).1
    have hi_c : AtlasInChart O (f'_q (c, φ_q a c z)) i :=
      (biq_atlasSame_inChart hAtlas (hf'_map_U.1 (a, z) (c, φ_q a c z) hza hzc ⟨htr.1, rfl⟩) hi_a).1
    have hi_bc : AtlasInChart O (f'_q (c, φ_q b c (φ_q a b z))) i := by
      rw [htr.2]; exact hi_c
    rw [hβ_pulled_eq a c i i z htr.1 hi_a hi_c,
      hβ_pulled_eq a b i i z hab hi_a hi_b,
      hβ_pulled_eq b c i i (φ_q a b z) hbc hi_b hi_bc]
    have hβii_a : β i i (atlasCoord φ (f'_q (a, z)) i) = 0 :=
      biq_β_self hAtlas hLamW hβW_coc (biq_atlasInChart_mem_U hAtlas hi_a)
    have hβii_b : β i i (atlasCoord φ (f'_q (b, φ_q a b z)) i) = 0 :=
      biq_β_self hAtlas hLamW hβW_coc (biq_atlasInChart_mem_U hAtlas hi_b)
    have hlam3 : lam_q a c z = lam_q b c (φ_q a b z) * lam_q a b z :=
      (hLamQ.2.2 a b c z hab hbc).symm
    dsimp only [β_expr]
    rw [hβii_a, hβii_b, htr.2, hlam3]
    ring
  -- Step 8: Assemble `IsOrdinaryObject Λ` for `(Z(h), 0)` and `(Z(h), β_pulled)`
  have hOrdZero : IsOrdinaryObject Λ U_q O_q φ_q ℓ_q lam_q aK_q τ_q (fun _ _ _ => 0) κ_q := by
    refine ⟨⟨⟨hAtlasQ, hLamQ, hOrdCore.1.1.2.2.1, hOrdCore.1.1.2.2.2.1, hOrdCore.1.1.2.2.2.2.1,
      hAKQ_diff, hAKQ_tr, hτQ_diff, hτQ_tr,
      fun _ _ => differentiableOn_const 0,
      fun _ _ _ _ _ _ => by ring,
      hCalQ₀.1, hCalQ₀.2.1, hCalQ₀.2.2.1, hCalQ₀.2.2.2.1, hCalQ₀.2.2.2.2⟩,
      ⟨u₀, hMarkQ₀, hRootQ₀⟩⟩, hLabelQ⟩
  have hOrdPulled : IsOrdinaryObject Λ U_q O_q φ_q ℓ_q lam_q aK_q τ_q β_pulled κ_q := by
    refine ⟨⟨⟨hAtlasQ, hLamQ, hOrdCore.1.1.2.2.1, hOrdCore.1.1.2.2.2.1, hOrdCore.1.1.2.2.2.2.1,
      hAKQ_diff, hAKQ_tr, hτQ_diff, hτQ_tr,
      hβ_pulled_diff, hβ_pulled_coc,
      hCalQ₀.1, hCalQ₀.2.1, hCalQ₀.2.2.1, hCalQ₀.2.2.2.1, hCalQ₀.2.2.2.2⟩,
      ⟨u₀, hMarkQ₀, hRootQ₀⟩⟩, hLabelQ⟩
  -- Step 9: `OrdinaryComparable` in both directions and explicit comparison `(ψ, V, V', f, f')`
  have hComp_ZW : OrdinaryComparable U_q O_q φ_q ℓ_q lam_q aK_q τ_q β_pulled κ_q
      U O φ ℓ lam aK τ β κ := by
    refine ⟨χ, V'_q, V_w, f'_q, f_w, E'_cal, B_co,
      hχ_an0, hχ0, hχ_fderiv0, hV'_nbhd, hV_nbhd, hf'_map_V', hf_map_V, hInv1, fun p q h => hInv2 q p h,
      hLines_q, hCentral_q, ?_, ?_, ?_, ?_, ?_⟩
    · intro a i
      have hsub : {z | z ∈ V'_q a ∧ AtlasInChart O (f'_q (a, z)) i} ⊆
          {z | z ∈ U_q a ∧ AtlasInChart O (f'_q (a, z)) i} :=
        fun z hz => ⟨(hV'_nbhd.1 a).2 hz.1, hz.2⟩
      exact ⟨(hE'_diff a i).mono hsub, (hBco_diff a i).mono hsub⟩
    · intro a b i j z z₂ hz hz₂ hsame hi hj
      exact hE'_tr a b i j z z₂ ((hV'_nbhd.1 a).2 hz) ((hV'_nbhd.1 b).2 hz₂) hsame hi hj
    · intro a i z hz hi
      exact hE'_pres a i z ((hV'_nbhd.1 a).2 hz) hi
    · intro a ζ b i hb hbV hfi hi
      exact hE'_κ a ζ b i hb ((hV'_nbhd.1 b).2 hbV) hfi hi
    · intro a b i j z hz _ _ hi hj
      rw [hβ_pulled_eq a b i j z hz hi hj]
      dsimp only [β_expr]
      ring
  have hComp_WZ : OrdinaryComparable U O φ ℓ lam aK τ β κ
      U_q O_q φ_q ℓ_q lam_q aK_q τ_q β_pulled κ_q :=
    hCompEquiv.2.2.2.2.1 hOrdPulled.1.1 hPart hComp_ZW
  have hComp_WZ_saved := hComp_WZ
  obtain ⟨ψ, V, V', f, f', E_w, _, hψ_an0, hψ0, hψ_fderiv0, hV_nbhd', hV'_nbhd',
    hf_map, hf'_map, hInv_w1, hInv_w2, hLines_w, hCentral_w,
    hEw_diff, hEw_tr, hEw_pres, hEw_κ, _⟩ := hComp_WZ
  have hψ_pull : ActualNonlinearMetricPullback.pullback ψ h =ᶠ[𝓝 (0 : MPt)] g :=
    hOrdBE.2.2.1 hUnlab hOrdPulled.1 hgPhys hPhysQ hψ_an0 hψ0 hψ_fderiv0
      hV_nbhd' hV'_nbhd' hf_map hf'_map hInv_w1 hInv_w2 hLines_w hCentral_w
      (fun i a => (hEw_diff i a).1) hEw_tr hEw_pres
  -- Step 10: Every root- and `κ`-calibrated lift `(W₁, E₁)` of `(f : W → Z(h))` strictly preserves `τ`
  have hRootLift_tau :
      ∀ (W₁ : ι → Set (Fin 3 → ℂ)) (E₁ : ι → Bool → (Fin 3 → ℂ) → ℂ),
        IsAtlasNbhd U O φ W₁ {p | ∃ a ζ, p = ℓ 0 a ζ} →
        (∀ i, W₁ i ⊆ V i) →
        (∀ i a, DifferentiableOn ℂ (E₁ i a) {y | y ∈ W₁ i ∧ AtlasInChart O_q (f (i, y)) a}) →
        (∀ i i₂ a a₂ y y₂, y ∈ W₁ i → y₂ ∈ W₁ i₂ → AtlasSame O φ (i, y) (i₂, y₂) →
          AtlasInChart O_q (f (i, y)) a → AtlasInChart O_q (f (i₂, y₂)) a₂ →
          E₁ i₂ a₂ y₂ * lam i i₂ y = lam_q a a₂ (atlasCoord φ_q (f (i, y)) a) * E₁ i a y) →
        (∀ i a y, y ∈ W₁ i → AtlasInChart O_q (f (i, y)) a →
          E₁ i a y ≠ 0 ∧
          aK_q a (atlasCoord φ_q (f (i, y)) a) *
              (transJac (fun y' => atlasCoord φ_q (f (i, y')) a) y).det =
            E₁ i a y ^ 4 * aK i y) →
        (∀ a ζ i b, AtlasInChart O (ℓ 0 a ζ) i → atlasCoord φ (ℓ 0 a ζ) i ∈ W₁ i →
          AtlasInChart O_q (f (i, atlasCoord φ (ℓ 0 a ζ) i)) b →
          AtlasInChart O_q (ℓ_q 0 a ζ) b →
          κ a ζ i = E₁ i b (atlasCoord φ (ℓ 0 a ζ) i) * κ_q a ζ b) →
        ∃ W₀ : ι → Set (Fin 3 → ℂ),
          IsAtlasNbhd U O φ W₀ {p | ∃ a ζ, p = ℓ 0 a ζ} ∧
          (∀ i, W₀ i ⊆ W₁ i) ∧
          (∀ i a y, y ∈ W₀ i → AtlasInChart O_q (f (i, y)) a →
            ∀ w, τ_q a (atlasCoord φ_q (f (i, y)) a)
              (fderiv ℂ (fun y' => atlasCoord φ_q (f (i, y')) a) y w) =
              E₁ i a y ^ 2 * τ i y w) := by
    intro W₁ E₁ hW₁_nbhd hW₁_sub hE₁_diff hE₁_tr hE₁_root hE₁_κ
    obtain ⟨W₀, hW₀_nbhd, hW₀_sub, hW₀_eq⟩ :=
      (hOrdBE.2.2.2.2 hUnlab hOrdPulled.1 hψ_an0 hψ0 hψ_fderiv0
        hV_nbhd' hV'_nbhd' hf_map hf'_map hInv_w1 hInv_w2 hLines_w hCentral_w).2
        W₁ V E₁ E_w hW₁_nbhd hV_nbhd' hW₁_sub (fun _ => Set.Subset.rfl)
        hE₁_diff (fun i a => (hEw_diff i a).1) hE₁_tr hEw_tr hE₁_root
        (fun i a y hy ha => ⟨(hEw_pres i a y hy ha).1, (hEw_pres i a y hy ha).2.1⟩)
        hE₁_κ hEw_κ
    refine ⟨W₀, hW₀_nbhd, hW₀_sub, fun i a y hyW₀ ha w => ?_⟩
    have hyW₁ : y ∈ W₁ i := hW₀_sub i hyW₀
    have hyV : y ∈ V i := hW₁_sub i hyW₁
    have hyU : y ∈ U i := (hW₀_nbhd.1 i).2 hyW₀
    have hsame : AtlasSame O φ (i, y) (i, y) := biq_atlasSame_refl hAtlas hyU
    have hinW₀ : AtlasIn O φ W₀ (i, y) := ⟨(i, y), hsame, hyW₀⟩
    have heq := hW₀_eq i i a a y y hyW₁ hyV hinW₀ hsame ha ha
    rw [biq_lam_self hAtlas hLamW hyU, mul_one,
      biq_lam_self hAtlasQ hLamQ (biq_atlasInChart_mem_U hAtlasQ ha), one_mul] at heq
    rw [← heq]
    exact (hEw_pres i a y hyV ha).2.2 w
  exact ⟨g, h, ρ, R₀, r, E_q, U_q, O_q, φ_q, Ψ_q, H_q, Γ_q, ℓ_q, tFactor, lam_q, aK_q, τ_q,
    β_pulled, κ_q, ψ, V, V', f, f',
    hgPhys, hgEinst, hΛ_eq, hgMinus0, hhEinst, hhNorm, hEqRad, hIso_gh, hIso_hg_saved, hNegWeyl0,
    hR₀_pos, hR₀_le_ρ, hParent_R₀, hSLQ, htF_diff, htF_base, hLamQ_sl, hτQ_desc,
    hOrdZero, hOrdPulled, hPhysQ,
    hψ_an0, hψ0, hψ_fderiv0, hψ_pull, hV_nbhd', hV'_nbhd', hf_map, hf'_map, hInv_w1, hInv_w2,
    hLines_w, hCentral_w, hComp_WZ_saved, hComp_ZW, hRootLift_tau⟩

end ProjectiveTwistorEinsteinGerms.Cards
