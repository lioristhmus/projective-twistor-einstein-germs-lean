module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_comparison_frame_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_recovered_affine_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_contact_scalars
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_canonical
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_incidence_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_twist_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_normal_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_rulings
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_twist
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_transition_theta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_1_contact_dual_calibration_v1`

Stage-1 proof (zero `Closed.C_*` imports) proving:
1. Central-sky chart neighborhoods are covered by nearby skies via `T_8_1_recovered_affine_clock`.
2. Canonical ray models `S_can` satisfy `IsRayObjectT Λ S_can` and `IsContactDualTranslation`.
3. Existence (with central-sky saturation across all charts) and germ uniqueness of
   `IsContactDualTranslation S V Tcal` on every admitted ray object `IsRayObjectT Λ S`
   (finite atlas) by recognition pullback along `T_4_3_ray_recognition` and
   `T_8_1_comparison_frame_pullback_v1`, extended across all chart overlaps by cocycle transport.
4. Existence of holomorphic calibrated chart transitions `IsCalibratedChartTransition` and
   Proposition 8.1 contact-affine chart comparisons `IsProp81ChartComparison`, upgraded to
   `AnalyticOnNhd ℂ` via `T_holo_osgood`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-! ### Part 1: Elementary atlas, linear algebra, and holomorphy helpers -/

private theorem atlasSame_refl_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem atlasSame_symm_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]
    exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]
    exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private theorem atlasSame_trans_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private theorem atlasCoord_overlap_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ (i, atlasCoord φ p i) p :=
    atlasSame_symm_p81 hA ⟨hi, rfl⟩
  have h2 : AtlasSame O φ p (j, atlasCoord φ p j) := ⟨hj, rfl⟩
  exact atlasSame_trans_p81 hA h1 h2

private theorem atlasInChart_of_atlasSame_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hq : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hq' : AtlasSame O φ q (j, atlasCoord φ q j) := ⟨hq, rfl⟩
  have h := atlasSame_trans_p81 hA hpq hq'
  exact ⟨h.1, h.2⟩

private theorem atlasCoord_mem_chart_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {j : ι} (hj : AtlasInChart O p j) :
    atlasCoord φ p j ∈ U j :=
  (hA.2.1 j p.1).2 (hA.2.2.2.2.1 p.1 j hj)

private theorem lineBundle_ne_zero_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {c : ι → ι → (Fin n → ℂ) → ℂ} (hA : IsHoloAtlas n U O φ)
    (hL : IsHoloLineBundle U O φ c) {i j : ι} {y : Fin n → ℂ} (hy : y ∈ O i j) :
    c i j y ≠ 0 := by
  have h1 : φ i j y ∈ O j i := hA.2.2.2.2.1 i j hy
  have hmul : c j i (φ i j y) * c i j y = c i i y := hL.2.2 i j i y hy h1
  rw [hL.2.1 i y ((hA.2.1 i j).2 hy)] at hmul
  intro h0
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

private theorem mulVec_finset_sum_p81 {ι : Type*} [DecidableEq ι] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℂ) (s : Finset ι) (f : ι → Fin r → ℂ) :
    M.mulVec (∑ k ∈ s, f k) = ∑ k ∈ s, M.mulVec (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [Matrix.mulVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.mulVec_add, ih, Finset.sum_insert ha]

private theorem dotProduct_transpose_mulVec_p81 {α : Type*} [Fintype α]
    (B : Matrix α α ℂ) (u w : α → ℂ) :
    dotProduct u (B.transpose.mulVec w) = dotProduct (B.mulVec u) w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem bundleForm_conj_p81 {r : ℕ} (B H : Matrix (Fin r) (Fin r) ℂ)
    (u v : Fin r → ℂ) :
    bundleForm (B.transpose * H * B) u v = bundleForm H (B.mulVec u) (B.mulVec v) := by
  simp only [bundleForm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact dotProduct_transpose_mulVec_p81 B u (H.mulVec (B.mulVec v))

private theorem bundleForm_smul_left_p81 {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (a : ℂ) (u v : Fin r → ℂ) :
    bundleForm H (a • u) v = a * bundleForm H u v := by
  simp only [bundleForm, smul_dotProduct, smul_eq_mul]

private theorem bundleForm_smul_right_p81 {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (a : ℂ) (u v : Fin r → ℂ) :
    bundleForm H u (a • v) = a * bundleForm H u v := by
  simp only [bundleForm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private theorem bundleForm_sum_left_p81 {ι : Type*} [DecidableEq ι] {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℂ) (s : Finset ι) (f : ι → Fin r → ℂ) (v : Fin r → ℂ) :
    bundleForm H (∑ k ∈ s, f k) v = ∑ k ∈ s, bundleForm H (f k) v := by
  induction s using Finset.induction_on with
  | empty => simp [bundleForm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [bundleForm, add_dotProduct]

private theorem bundleForm_sum_right_p81 {ι : Type*} [DecidableEq ι] {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℂ) (u : Fin r → ℂ) (s : Finset ι) (f : ι → Fin r → ℂ) :
    bundleForm H u (∑ k ∈ s, f k) = ∑ k ∈ s, bundleForm H u (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [bundleForm, Matrix.mulVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [bundleForm, Matrix.mulVec_add, dotProduct_add]

private theorem differentiableOn_finset_sum_p81 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → E → ℂ) (U : Set E) (hf : ∀ k ∈ s, DifferentiableOn ℂ (f k) U) :
    DifferentiableOn ℂ (fun y => ∑ k ∈ s, f k y) U := by
  induction s using Finset.induction_on with
  | empty =>
    simp [differentiableOn_const]
  | insert a s ha ih =>
    have hEq : (fun y => ∑ k ∈ insert a s, f k y) = fun y => f a y + ∑ k ∈ s, f k y := by
      ext y; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem differentiableOn_mulVec_coord_p81 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M : E → Matrix (Fin 6) (Fin 6) ℂ} {v : E → (Fin 6 → ℂ)}
    {U : Set E} (hM : ∀ a b, DifferentiableOn ℂ (fun y => M y a b) U)
    (hv : DifferentiableOn ℂ v U) (s : Fin 6) :
    DifferentiableOn ℂ (fun y => (M y).mulVec (v y) s) U := by
  have hEq : (fun y => (M y).mulVec (v y) s) = fun y => ∑ k : Fin 6, M y s k * v y k := by
    ext y; simp [Matrix.mulVec, dotProduct]
  rw [hEq]
  refine differentiableOn_finset_sum_p81 Finset.univ _ U fun k _ => (hM s k).mul ?_
  exact fun y hy =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).differentiableAt.comp_differentiableWithinAt
      y (hv y hy)

private theorem differentiableOn_inv_p81 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {U : Set E} (hg : DifferentiableOn ℂ g U) (hg0 : ∀ x ∈ U, g x ≠ 0) :
    DifferentiableOn ℂ (fun x => (g x)⁻¹) U := by
  intro x hx
  have hInv : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) (g x) := differentiableAt_inv (hg0 x hx)
  exact hInv.comp_differentiableWithinAt x (hg x hx)

private theorem differentiableOn_div_p81 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {U : Set E} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hg0 : ∀ x ∈ U, g x ≠ 0) :
    DifferentiableOn ℂ (fun x => f x / g x) U := by
  have hEq : (fun x => f x / g x) = fun x => f x * (g x)⁻¹ := by
    ext x; exact div_eq_mul_inv (f x) (g x)
  rw [hEq]
  exact hf.mul (differentiableOn_inv_p81 hg hg0)

private theorem analyticAt_finset_sum_p81 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → E → F) (y : E) (hf : ∀ k ∈ s, AnalyticAt ℂ (f k) y) :
    AnalyticAt ℂ (fun x => ∑ k ∈ s, f k x) y := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : F)) y)
  | insert a s ha ih =>
    have hEq : (fun x => ∑ k ∈ insert a s, f k x) = fun x => f a x + ∑ k ∈ s, f k x := by
      ext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem holo_to_analytic_vec_p81 (hOsgood : T_holo_osgood) {U : Set P81RayChart}
    (hU : IsOpen U) {f : P81RayChart → P81RayChart} (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  have hDecomp : f = fun x => ∑ k : Fin 5, f x k • (Pi.single k (1 : ℂ) : P81RayChart) := by
    ext x j
    simp [Finset.sum_apply, Pi.single_apply]
  intro y hy
  rw [hDecomp]
  refine analyticAt_finset_sum_p81 Finset.univ _ y fun k _ => ?_
  have hfk : DifferentiableOn ℂ (fun x => f x k) U := fun x hx =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k).differentiableAt.comp_differentiableWithinAt
      x (hf x hx)
  exact (hOsgood P81RayChart U (fun x => f x k) hU hfk y hy).smul analyticAt_const

private theorem affine_analytic_of_contactAffine_p81 (A : P81SourceComparison)
    (α β : P81ContactForm) (hA : A.IsContactAffine α β) :
    AnalyticOnNhd ℂ A.affine A.affineSource := by
  obtain ⟨hK, _, hd, hu, h0, _⟩ := hA
  intro p hp
  have hBase := (hK p.1 hp.1).comp analyticAt_fst
  have hMultiplier := ((hd p.1 hp.1).inv (h0 p.1 hp.1)).comp analyticAt_fst
  have hShift := (hu p.1 hp.1).comp analyticAt_fst
  exact hBase.prod ((hMultiplier.mul analyticAt_snd).add hShift)

/-- Existence of a tangent vector `v` with `skyKod ≠ 0` at any point of a complete sky `IsSkyAt`. -/
private theorem exists_skyKod_ne_zero_of_isSkyAt_p81 {ι : Type}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {x : MPt}
    (hSky : IsSkyAt O φ α c Q x) {a b : Bool} {z : ℂ × ℂ} {i : ι}
    (hIn : AtlasInChart O (Q x a b z) i) :
    ∃ v : MPt, skyKod φ α Q x v a b z i ≠ 0 := by
  obtain ⟨s, hsSec, hsNZ⟩ := hSky.2.2.2.1
  let p₁ : Bool → ℂ → ℂ := fun a' ζ => if a' = a then 1 else ζ
  let p₂ : Bool → ℂ → ℂ := fun b' η => if b' = b then 1 else η
  let s₀ : Bool → Bool → ℂ × ℂ → ι → ℂ :=
    fun a' b' w j => p₁ a' w.1 * p₂ b' w.2 * s a' b' w j
  have hs₀ : IsSkyLineSection O φ c (Q x) 0 0 s₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a' b' j
      have hp1 : DifferentiableOn ℂ (fun w : ℂ × ℂ => p₁ a' w.1)
          {w | AtlasInChart O (Q x a' b' w) j} := by
        dsimp only [p₁]
        by_cases h : a' = a
        · simp only [h, ↓reduceIte]; exact differentiableOn_const 1
        · simp only [h, ↓reduceIte]; exact differentiableOn_fst
      have hp2 : DifferentiableOn ℂ (fun w : ℂ × ℂ => p₂ b' w.2)
          {w | AtlasInChart O (Q x a' b' w) j} := by
        dsimp only [p₂]
        by_cases h : b' = b
        · simp only [h, ↓reduceIte]; exact differentiableOn_const 1
        · simp only [h, ↓reduceIte]; exact differentiableOn_snd
      exact (hp1.mul hp2).mul (hsSec.1 a' b' j)
    · intro a' b' w j j' hj hj'
      dsimp only [s₀]
      rw [hsSec.2.1 a' b' w j j' hj hj']
      ring
    · intro b' w j hw1 hInF hInT
      dsimp only [s₀, p₁]
      rw [hsSec.2.2.1 b' w j hw1 hInF hInT]
      cases a
      · simp only [↓reduceIte, Bool.true_eq_false, zpow_zero, zpow_neg_one, one_mul]
        ring
      · simp only [Bool.false_eq_true, ↓reduceIte, zpow_zero, zpow_neg_one, one_mul]
        calc w.1 * p₂ b' w.2 * (w.1⁻¹ * s true b' (w.1⁻¹, w.2) j)
            = (w.1 * w.1⁻¹) * (p₂ b' w.2 * s true b' (w.1⁻¹, w.2) j) := by ring
          _ = p₂ b' w.2 * s true b' (w.1⁻¹, w.2) j := by rw [mul_inv_cancel₀ hw1, one_mul]
    · intro a' w j hw2 hInF hInT
      dsimp only [s₀, p₂]
      rw [hsSec.2.2.2 a' w j hw2 hInF hInT]
      cases b
      · simp only [↓reduceIte, Bool.true_eq_false, zpow_zero, zpow_neg_one, one_mul, mul_one]
        ring
      · simp only [Bool.false_eq_true, ↓reduceIte, zpow_zero, zpow_neg_one, one_mul, mul_one]
        calc p₁ a' w.1 * w.2 * (w.2⁻¹ * s a' true (w.1, w.2⁻¹) j)
            = (w.2 * w.2⁻¹) * (p₁ a' w.1 * s a' true (w.1, w.2⁻¹) j) := by ring
          _ = p₁ a' w.1 * s a' true (w.1, w.2⁻¹) j := by rw [mul_inv_cancel₀ hw2, one_mul]
  obtain ⟨v, hv⟩ := hSky.2.2.2.2.2.1 s₀ hs₀
  refine ⟨v, ?_⟩
  rw [← hv a b z i hIn]
  dsimp only [s₀, p₁, p₂]
  simp only [↓reduceIte, one_mul]
  exact hsNZ a b z i hIn

/-- Change of chart for `skyKod` under `IsHoloAtlas`, `IsHoloContact`, and `IsAtlasHolOn`. -/
private theorem skyKod_chart_change_p81 (hAtlasChart : T_4_2_ray_atlas_chart) {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) (hC : IsHoloContact U O φ α c)
    {W : Set MPt}
    (hHol : ∀ a b, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun q : MPt × (ℂ × ℂ) => Q q.1 a b q.2))
    {x : MPt} (hx : x ∈ W) {a b : Bool} {z : ℂ × ℂ} {i i' : ι}
    (hi : AtlasInChart O (Q x a b z) i) (hi' : AtlasInChart O (Q x a b z) i') (v : MPt) :
    skyKod φ α Q x v a b z i' =
      c i i' (atlasCoord φ (Q x a b z) i) * skyKod φ α Q x v a b z i := by
  obtain ⟨j₀, hj₀In, hj₀D⟩ := hHol a b (x, z) ⟨hx, Set.mem_univ z⟩
  have hEmb : ContinuousAt (fun x' : MPt => (x', z)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hHolJ0 : IsAtlasHolAt O φ (fun x' => Q x' a b z) x j₀ := by
    refine ⟨hEmb.eventually hj₀In, ?_⟩
    have hPair : DifferentiableAt ℂ (fun x' : MPt => (x', z)) x :=
      differentiableAt_id.prodMk (differentiableAt_const z)
    show DifferentiableAt ℂ ((fun q : MPt × (ℂ × ℂ) => atlasCoord φ (Q q.1 a b q.2) j₀) ∘
      (fun x' : MPt => (x', z))) x
    exact hj₀D.comp x hPair
  have hHolI : IsAtlasHolAt O φ (fun x' => Q x' a b z) x i :=
    (hAtlasChart MPt ι 5 U O φ (fun x' => Q x' a b z) x i j₀ hA hHolJ0 hi).1
  have hEv : ∀ᶠ x' in 𝓝 x,
      atlasCoord φ (Q x' a b z) i' = φ i i' (atlasCoord φ (Q x' a b z) i) :=
    (hAtlasChart MPt ι 5 U O φ (fun x' => Q x' a b z) x i' i hA hHolI hi').2
  have hOv := atlasCoord_overlap_p81 hA hi hi'
  have hφD : DifferentiableAt ℂ (φ i i') (atlasCoord φ (Q x a b z) i) :=
    (hA.2.2.2.1 i i' _ hOv.1).differentiableAt ((hA.2.1 i i').1.mem_nhds hOv.1)
  have hEqF : fderiv ℂ (fun x' => atlasCoord φ (Q x' a b z) i') x =
      (fderiv ℂ (φ i i') (atlasCoord φ (Q x a b z) i)).comp
        (fderiv ℂ (fun x' => atlasCoord φ (Q x' a b z) i) x) := by
    have h1 : fderiv ℂ (fun x' => atlasCoord φ (Q x' a b z) i') x =
        fderiv ℂ ((φ i i') ∘ (fun x' => atlasCoord φ (Q x' a b z) i)) x :=
      Filter.EventuallyEq.fderiv_eq hEv
    rw [h1]
    exact fderiv_comp x hφD hHolI.2
  simp only [skyKod, hEqF, ContinuousLinearMap.comp_apply, ← hOv.2]
  exact hC.2.2.2.2 i i' (atlasCoord φ (Q x a b z) i) hOv.1 _

/-! ### Part 2: Canonical ray algebra helpers -/

private theorem p1Normal_norm_le_one_p81 (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  dsimp only [p1Normal]
  split_ifs with h
  · exact h
  · have hlt : 1 < ‖ζ‖ := not_le.mp h
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt hlt)

private theorem p1Spinor_p1Normal_p81 (a : Bool) (ζ : ℂ) (s : SpinIndex) :
    p1Spinor a ζ s =
      (if ‖ζ‖ ≤ 1 then 1 else ζ) * p1Spinor (p1Normal a ζ).1 (p1Normal a ζ).2 s := by
  dsimp only [p1Normal]
  split_ifs with h
  · simp
  · have hζ : ζ ≠ 0 := by
      intro h0
      apply h
      simp [h0]
    cases a <;> fin_cases s <;> simp [p1Spinor, p1Hat, hζ]

private theorem nullDir_eq_skyMult_smul_p81 (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  ext p
  simp only [nullDir, skyChart, skyCoord, skyMult, Pi.smul_apply, smul_eq_mul]
  rw [p1Spinor_p1Normal_p81 a z.1 p.1, p1Spinor_p1Normal_p81 b z.2 p.2]
  ring

private theorem trTheta_smul_p81 (c : ℂ) (v : Point) :
    trTheta (c • v) = c • trTheta v := by
  ext l
  fin_cases l <;> simp [trTheta, trVec]

private theorem metricPair_metric_nullDir_self_p81 (c : Bool × Bool) (z : ℂ × ℂ) :
    metricPair FixedTangent.metric (nullDir c z) (nullDir c z) = 0 := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    FixedTangent.metric, FixedTangent.epsilonLower, nullDir, p1Spinor, p1Hat]
  cases c.1 <;> cases c.2 <;> norm_num <;> ring

private theorem metricPair_of_frame_orth_p81 {m F : Matrix Index Index ℂ}
    (hF : F.transpose * m * F = FixedTangent.metric) (u v : Point) :
    metricPair m (F.mulVec u) (F.mulVec v) = metricPair FixedTangent.metric u v := by
  calc metricPair m (F.mulVec u) (F.mulVec v)
      = dotProduct u (F.transpose.mulVec (m.mulVec (F.mulVec v))) :=
          (dotProduct_transpose_mulVec_p81 F u (m.mulVec (F.mulVec v))).symm
    _ = dotProduct u ((F.transpose * m * F).mulVec v) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = metricPair FixedTangent.metric u v := by rw [hF]; rfl

private theorem trFrameMat_mulVec_p81 (F : Matrix Index Index ℂ) (u : Fin 6 → ℂ) :
    (trFrameMat F).mulVec u = trFrame F u := by
  ext l
  fin_cases l <;>
    simp only [Matrix.mulVec, dotProduct, trFrameMat, Matrix.of_apply, Fin.sum_univ_six,
      trFrame, trVec, trMu, trIdx, trUnIdx, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.single_apply] <;>
    norm_num <;> ring

private theorem trFrame_trTheta_p81 (F : Matrix Index Index ℂ) (v : Point) :
    trFrame F (trTheta v) = trTheta (F.mulVec v) := by
  ext l
  fin_cases l <;>
    simp only [trFrame, trTheta, trVec, trMu, trIdx, trUnIdx, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

private theorem bundleForm_trFormMatAt_p81 (m : Matrix Index Index ℂ) (u u' : Fin 6 → ℂ) :
    bundleForm (trFormMatAt m) u u' = trFormAt m u u' := by
  simp only [bundleForm, Matrix.mulVec, dotProduct, trFormMatAt, Matrix.of_apply,
    Fin.sum_univ_six, trFormAt, metricPair, trMu, trIdx, Fintype.sum_prod_type,
    Fin.sum_univ_two, Pi.single_apply]
  norm_num
  ring

private theorem trFormAt_trTheta_p81 (m : Matrix Index Index ℂ) (u v : Point) :
    trFormAt m (trTheta u) (trTheta v) = metricPair m u v := by
  have hMu : ∀ w : Point, trMu (trTheta w) = w := by
    intro w
    ext p
    rcases p with ⟨p1, p2⟩
    fin_cases p1 <;> fin_cases p2 <;> simp [trMu, trTheta, trVec, trIdx, trUnIdx]
  dsimp only [trFormAt]
  rw [hMu u, hMu v]
  simp only [trTheta, trVec, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add]

private theorem rayTheta_trConnCLM_trX_p81 (Λ : ℂ) (g : MetricField) (x v : MPt) :
    rayTheta (trConnCLM Λ g) (fun _ => trX) x v = trTheta v := by
  ext l
  have hMu5 : trMu (Pi.single (5 : Fin 6) (1 : ℂ) : Fin 6 → ℂ) = 0 := by
    ext p
    rcases p with ⟨p1, p2⟩
    fin_cases p1 <;> fin_cases p2 <;> simp [trMu, trIdx]
  have hTr5 : ∀ a : Index,
      trConn Λ g x (Pi.single a 1) (Pi.single (5 : Fin 6) 1) = trVec 0 (Pi.single a 1) 0 := by
    intro a
    dsimp only [trConn]
    rw [hMu5]
    have hMP0 : metricPair (g x) (Pi.single a 1) 0 = 0 := by
      simp [metricPair, Matrix.mulVec_zero]
    have hCh0 : christoffelAction g x (Pi.single a 1) 0 = 0 := by
      ext m; simp [christoffelAction]
    have h0 : (Pi.single (5 : Fin 6) (1 : ℂ) : Fin 6 → ℂ) 0 = 0 := by simp
    have h5 : (Pi.single (5 : Fin 6) (1 : ℂ) : Fin 6 → ℂ) 5 = 1 := by simp
    rw [hMP0, hCh0, h0, h5]
    simp
  have hf0 : fderiv ℂ (fun _ : MPt => trX) x v l = 0 := by
    rw [(hasFDerivAt_const trX x).fderiv]
    rfl
  dsimp only [rayTheta]
  rw [hf0]
  simp only [zero_add, Fin.sum_univ_six, trX, trVec, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one, trConnCLM, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hTr5]
  fin_cases l <;>
    simp [trTheta, trVec, trUnIdx, Pi.single_apply]

private theorem tractorT_slot_eq_one_p81 {ι : Type} (e : ι ≃ Bool × Bool) (j : ι)
    (w : Fin 5 → ℂ) :
    tractorT e j w (trIdx (p1Hat (e j).1, p1Hat (e j).2)) = 1 := by
  rcases h : e j with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;>
    simp [tractorT, trTheta, trVec, trIdx, trUnIdx, p1Hat, nullDir, p1Spinor, h]

/-! ### Part 3: Clause (1) — Central-sky neighborhood covering by nearby skies -/

private theorem central_sky_nhd_covered_p81
    (hClock : T_8_1_recovered_affine_clock) (hRecog : T_4_3_ray_recognition)
    (Λ : ℂ) (ι : Type) (hι : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT Λ S) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 a b z₀) i →
        ∀ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) →
          ∀ᶠ y in 𝓝 (atlasCoord φ (Q 0 a b z₀) i),
            ∃ x ∈ W₀, ∃ z : ℂ × ℂ,
              AtlasInChart O (Q x a b z) i ∧ atlasCoord φ (Q x a b z) i = y := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  have hA : IsHoloAtlas 5 U O φ := hS.1.1.1
  obtain ⟨g, hgRec, hgEin⟩ := (hRecog Λ ι hι _ hS).1.1
  obtain ⟨κ, S', _, _, lab, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hPatch⟩ := hClock Λ ι _ hS g hgRec hgEin
  rcases S' with ⟨U', O', φ', α', c', Q', G', H', I', Y', T'⟩
  intro a b z₀ i hInI W₀ hW₀
  obtain ⟨P, hSpin, hPatchAt, _⟩ := hPatch a b z₀
  let i₀ := P.sourceChart
  have ha : P.sourceSpin.1 = a := congrArg Prod.fst hSpin
  have hb : P.sourceSpin.2 = b := congrArg Prod.snd hSpin
  let y₀ := atlasCoord φ (Q 0 a b z₀) i
  let yP := atlasCoord φ (Q 0 a b z₀) i₀
  have h0Mem : (0, z₀) ∈ P.box.source := hPatchAt.1
  have hBoxEq : ∀ u, P.box u =
      (atlasCoord φ (Q u.1 a b u.2) i₀,
        u.1 (p1Hat (lab P.targetChart).1, p1Hat (lab P.targetChart).2)) := by
    intro u
    simpa only [ha, hb] using hPatchAt.2.1 u
  have hSymmCont : ContDiffAt ℂ 2 P.box.symm (yP, 0) := by
    simpa only [ha, hb, yP] using hPatchAt.2.2.2.1
  have hInI0Ev : ∀ᶠ u in 𝓝 ((0 : MPt), z₀), AtlasInChart O (Q u.1 a b u.2) i₀ := by
    simpa only [ha, hb] using hPatchAt.2.2.2.2.1
  have hInI0 : AtlasInChart O (Q 0 a b z₀) i₀ := hInI0Ev.self_of_nhds
  have hEvYP : ∀ᶠ y in 𝓝 yP,
      y ∈ U i₀ ∧ AtlasSame O φ (Q (P.box.symm (y, 0)).1 a b (P.box.symm (y, 0)).2) (i₀, y) := by
    have hRaw := hPatchAt.2.2.2.2.2.1
    dsimp only [] at hRaw
    rw [ha, hb] at hRaw
    filter_upwards [hRaw] with y hy
    exact ⟨hy.1, hy.2.1⟩
  have hOv : y₀ ∈ O i i₀ ∧ φ i i₀ y₀ = yP := atlasCoord_overlap_p81 hA hInI hInI0
  have hBox0 : P.box (0, z₀) = (yP, 0) := by
    rw [hBoxEq (0, z₀)]
    rfl
  have hSymm0 : P.box.symm (yP, 0) = (0, z₀) := by
    rw [← hBox0]
    exact P.box.left_inv h0Mem
  have hPairCont : ContinuousAt (fun y : Fin 5 → ℂ => (y, (0 : ℂ))) yP :=
    continuousAt_id.prodMk continuousAt_const
  have hSymmAt : ContinuousAt (fun y : Fin 5 → ℂ => P.box.symm (y, (0 : ℂ))) yP :=
    hSymmCont.continuousAt.comp_of_eq hPairCont rfl
  have hXCont : ContinuousAt (fun y : Fin 5 → ℂ => (P.box.symm (y, (0 : ℂ))).1) yP :=
    continuous_fst.continuousAt.comp hSymmAt
  have hXW₀ : ∀ᶠ y in 𝓝 yP, (P.box.symm (y, 0)).1 ∈ W₀ :=
    hXCont.eventually (by dsimp only []; rw [hSymm0]; exact hW₀)
  have hφCont : ContinuousAt (φ i i₀) y₀ :=
    (hA.2.2.2.1 i i₀).continuousOn.continuousAt ((hA.2.1 i i₀).1.mem_nhds hOv.1)
  have hPull : ∀ᶠ y in 𝓝 y₀,
      (P.box.symm (φ i i₀ y, 0)).1 ∈ W₀ ∧
      AtlasSame O φ (Q (P.box.symm (φ i i₀ y, 0)).1 a b (P.box.symm (φ i i₀ y, 0)).2)
        (i₀, φ i i₀ y) := by
    have hBoth : ∀ᶠ y' in 𝓝 yP,
        (P.box.symm (y', 0)).1 ∈ W₀ ∧
        AtlasSame O φ (Q (P.box.symm (y', 0)).1 a b (P.box.symm (y', 0)).2) (i₀, y') := by
      filter_upwards [hXW₀, hEvYP] with y' hyW hySame
      exact ⟨hyW, hySame.2⟩
    exact hφCont.eventually (by rw [hOv.2]; exact hBoth)
  filter_upwards [(hA.2.1 i i₀).1.mem_nhds hOv.1, hPull] with y hyO ⟨hyW, hySame⟩
  refine ⟨(P.box.symm (φ i i₀ y, 0)).1, hyW, (P.box.symm (φ i i₀ y, 0)).2, ?_⟩
  have hToI : AtlasSame O φ (i₀, φ i i₀ y) (i, y) :=
    ⟨hA.2.2.2.2.1 i i₀ hyO, hA.2.2.2.2.2.1 i i₀ y hyO⟩
  have hQToI := atlasSame_trans_p81 hA hySame hToI
  exact ⟨hQToI.1, hQToI.2⟩

/-! ### Part 4: Canonical ray geometry is `IsRayObjectT` and `IsContactDualTranslation` -/

private theorem canonical_model_contactDual_p81
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hCanon : T_4_2_ray_canonical)
    (hSkyInc : T_4_2_sky_incidence_core)
    (hBundle : T_4_2_tractor_bundle_core)
    (hFrame : T_4_2_ray_frame_core)
    (hTwistSec : T_4_2_ray_twist_section)
    (hNormal : T_4_2_tractor_normal_core)
    (hRulings : T_4_2_ray_rulings)
    (hBranch : T_4_2_sky_branch)
    (hKod : T_4_2_sky_kodaira)
    (hTwist : T_4_2_sky_twist)
    (hTransTheta : T_4_2_ray_transition_theta)
    (hTransNull : T_4_2_tractor_transport_null)
    (hFrameMat : T_4_2_tractor_frame_matrix)
    (Λ : ℂ) (g : MetricField) (hgEin : IsMarkedEinsteinGerm Λ g) :
    ∃ (S_can : RayTuple (Bool × Bool)) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
      (R T : ℝ),
      S_can = ((fun i => canonChart R i),
        (fun i j => hitOverlap F γ T R i j),
        hitTransition F γ T R (Equiv.refl (Bool × Bool)),
        hilbertForm g F (Equiv.refl (Bool × Bool)),
        hitContactScale F γ T (Equiv.refl (Bool × Bool))
          (hitTransition F γ T R (Equiv.refl (Bool × Bool))),
        skyFamily F γ T R (Equiv.refl (Bool × Bool)),
        tractorTransition F γ P T (Equiv.refl (Bool × Bool))
          (hitTransition F γ T R (Equiv.refl (Bool × Bool))),
        tractorChartForm, tractorI Λ, tractorY, tractorT (Equiv.refl (Bool × Bool))) ∧
      IsRayObjectT Λ S_can ∧
      IsCanonicalRayOf Λ g S_can ∧
      IsContactDualTranslation S_can (fun i => canonChart R i)
        (tractorT (Equiv.refl (Bool × Bool))) ∧
      ∀ (i j : Bool × Bool), ∀ w ∈ hitOverlap F γ T R i j,
        (tractorTransition F γ P T (Equiv.refl (Bool × Bool))
            (hitTransition F γ T R (Equiv.refl (Bool × Bool))) i j w).mulVec
          (tractorT (Equiv.refl (Bool × Bool)) i w) =
          (hitContactScale F γ T (Equiv.refl (Bool × Bool))
            (hitTransition F γ T R (Equiv.refl (Bool × Bool))) i j w)⁻¹ •
            tractorT (Equiv.refl (Bool × Bool)) j
              (hitTransition F γ T R (Equiv.refl (Bool × Bool)) i j w) := by
  obtain ⟨F, γ, P, ρ₀, R, K, T, hFlow, hTrans, hAll⟩ := hCanon Λ g hgEin
  let e : (Bool × Bool) ≃ (Bool × Bool) := Equiv.refl (Bool × Bool)
  let φc := hitTransition F γ T R e
  obtain ⟨hHitT, hCanOf⟩ := hAll (Bool × Bool) e
  have hRpos : 0 < R := hFlow.1
  have h3RT : 3 * R ≤ T := hFlow.2.1
  let Uc : (Bool × Bool) → Set (Fin 5 → ℂ) := fun i => canonChart R (e i)
  let Oc : (Bool × Bool) → (Bool × Bool) → Set (Fin 5 → ℂ) :=
    fun i j => hitOverlap F γ T R (e i) (e j)
  let αc := hilbertForm g F e
  let cc := hitContactScale F γ T e φc
  let Qc := skyFamily F γ T R e
  let Gc := tractorTransition F γ P T e φc
  let Hc : (Bool × Bool) → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ := tractorChartForm
  let Ic : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ) := tractorI Λ
  let Yc : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ) := tractorY
  let Tc : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ) := tractorT e
  let Sc : RayTuple (Bool × Bool) := (Uc, Oc, φc, αc, cc, Qc, Gc, Hc, Ic, Yc, Tc)
  have hInc : IsSkyIncidence Uc Oc φc αc cc Qc :=
    hSkyInc g F γ ρ₀ R K T R T (Bool × Bool) e φc hFlow hRpos le_rfl h3RT le_rfl hHitT
  have hBnd := hBundle Λ g F γ P ρ₀ R K T R T (Bool × Bool) e φc hFlow hTrans
    hRpos le_rfl h3RT le_rfl hHitT
  have hFrAll := hFrame Λ g F γ P ρ₀ R K T R T (Bool × Bool) e φc hFlow hTrans
    hRpos le_rfl h3RT le_rfl hHitT
  have hTwSec := hTwistSec Λ g F γ P ρ₀ R K T R T (Bool × Bool) e φc hFlow hTrans
    hRpos le_rfl h3RT le_rfl hHitT
  have hNorm := hNormal Λ g hgEin
  have hRul := hRulings g F γ ρ₀ R K T R T (Bool × Bool) e φc hFlow hRpos le_rfl h3RT le_rfl
    hHitT hgEin.2.2.1
  have hR5pos : 0 < R / 5 := by linarith
  have hBallMem : Metric.ball (0 : MPt) (R / 5) ∈ 𝓝 (0 : MPt) := Metric.ball_mem_nhds 0 hR5pos
  have hRayData : IsRayData Λ Uc Oc φc αc cc Qc Gc Hc Ic Yc Tc := by
    refine ⟨hInc, hBnd.1, hBnd.2.1, hBnd.2.2.1, hBnd.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · intro i y _
      exact (hBnd.2.2.2.2.2.1 i y).1
    · intro i y _
      exact (hBnd.2.2.2.2.2.1 i y).2
    · have hFr0 := hFrAll 0 (by simpa using hR5pos)
      exact ⟨skyFrame F γ P T R e φc 0, hFr0.1,
        fun a b z i hIn => (hFr0.2.2.2 a b z i hIn).1⟩
    · filter_upwards [hBallMem] with x hx
      have hx' : ‖x‖ < R / 5 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact ⟨skyTransl F γ T R e φc x, hTwSec x hx'⟩
  have hRayObj : IsRayObjectT Λ Sc := by
    refine ⟨hRayData, ?_, hRul.1, hRul.2⟩
    refine ⟨skyFrame F γ P T R e φc, trConnCLM Λ g, fun _ => trI Λ, fun _ => trX,
      fun y => trFormMatAt (g y), ?_, ?_⟩
    · filter_upwards [hBallMem, hNorm] with x hx hNx
      have hx' : ‖x‖ < R / 5 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact ⟨hFrAll x hx', hNx.1⟩
    · have hN0 := hNorm.self_of_nhds
      rw [hN0.2, hgEin.2.2.1]
  have hCanFrameEv : ∀ᶠ x in 𝓝 (0 : MPt),
      IsRayFrameAt Oc φc Qc Gc Hc Ic Yc Tc (skyFrame F γ P T R e φc) (trConnCLM Λ g)
        (fun _ => trI Λ) (fun _ => trX) (fun y => trFormMatAt (g y)) x := by
    filter_upwards [hBallMem] with x hx
    exact hFrAll x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hDualCan : IsContactDualTranslation Sc Uc Tc := by
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun i => ⟨hInc.1.1 i, Set.Subset.rfl⟩, ?_⟩
      rintro p ⟨a, b, z, rfl⟩
      have hBr0 := (hBranch g F γ ρ₀ R K T R T hFlow hRpos le_rfl h3RT le_rfl).1 0
        (skyChart a b z) (skyCoord a b z) (by simpa using hR5pos)
        (by show ‖(p1Normal a z.1).2‖ < 5 / 4; linarith [p1Normal_norm_le_one_p81 a z.1])
        (by show ‖(p1Normal b z.2).2‖ < 5 / 4; linarith [p1Normal_norm_le_one_p81 b z.2])
      have hpU : (Qc 0 a b z).2 ∈ Uc (Qc 0 a b z).1 := by
        simpa only [Qc, Uc, skyFamily, Equiv.apply_symm_apply] using hBr0.1.1
      exact ⟨Qc 0 a b z, atlasSame_refl_p81 hInc.1 hpU, hpU⟩
    · exact ⟨fun _ _ => (1 : ℂ), fun _ => differentiableOn_const 1,
        fun i y _ => ⟨one_ne_zero, by simp⟩⟩
    · intro E' A' ιI' ξ' Hm' hFr'
      have hIndep := hPull.1 Λ (Bool × Bool) Uc Oc φc αc cc Qc Gc Hc Ic Yc Tc hRayData
        (skyFrame F γ P T R e φc) E' (trConnCLM Λ g) A' (fun _ => trI Λ) (fun _ => trX)
        ιI' ξ' (fun y => trFormMatAt (g y)) Hm' hCanFrameEv hFr'
      filter_upwards [hBallMem, hIndep] with x hx hEq
      have hx' : ‖x‖ < R / 5 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hxR : ‖x‖ < R := by linarith
      intro a b z i hIn _ v
      rw [(hEq a b z i hIn).2 v]
      simp only [rayTheta_trConnCLM_trX_p81]
      let c₀ := skyChart a b z
      let ζ₀ := skyCoord a b z
      let i₀ : Bool × Bool := e.symm c₀
      let br := skyBranch F γ T R x c₀ ζ₀
      let w₀ := br.1
      let s₀ := br.2.1
      let τ₀ := br.2.2
      let k₀ := (F x).mulVec (nullDir c₀ ζ₀)
      let y₀ := hitBase c₀ w₀
      let kFull := (F x).mulVec (nullDir (a, b) z)
      have hζ1 : ‖ζ₀.1‖ ≤ 1 := p1Normal_norm_le_one_p81 a z.1
      have hζ2 : ‖ζ₀.2‖ ≤ 1 := p1Normal_norm_le_one_p81 b z.2
      have hBr := (hBranch g F γ ρ₀ R K T R T hFlow hRpos le_rfl h3RT le_rfl).1 x c₀ ζ₀ hx'
        (by linarith) (by linarith)
      have hw₀Chart : w₀ ∈ canonChart R c₀ := hBr.1.1
      have hy₀R : ‖y₀‖ < R := hw₀Chart.1
      have hHit : canonHitAt F γ T x k₀ c₀ w₀ s₀ τ₀ := hBr.1.2.2
      have hτ₀T : ‖τ₀‖ < T := hHit.1
      have hk₀K : ‖k₀‖ < K := hFlow.2.2.2.2.2.2.2.1 c₀ x ζ₀ hxR (by linarith) (by linarith)
      have hFxOrth : (F x).transpose * g x * F x = FixedTangent.metric :=
        (hFlow.2.2.2.2.2.1.2 x (by simpa [Metric.mem_ball, dist_zero_right] using hxR)).2.1
      have hFy₀Orth : (F y₀).transpose * g y₀ * F y₀ = FixedTangent.metric :=
        (hFlow.2.2.2.2.2.1.2 y₀ (by simpa [Metric.mem_ball, dist_zero_right] using hy₀R)).2.1
      have hk₀Null : metricPair (g x) k₀ k₀ = 0 := by
        rw [metricPair_of_frame_orth_p81 hFxOrth]
        exact metricPair_metric_nullDir_self_p81 c₀ ζ₀
      have hNullTr := hTransNull Λ g γ P ρ₀ R K T hFlow.2.2.2.2.1 hFlow.2.2.2.2.2.2.1 hTrans
        hFlow.2.2.2.2.2.2.2.2.1 x k₀ hxR hk₀K hk₀Null τ₀ hτ₀T
      have hSumSky : ∀ u : Fin 6 → ℂ,
          (∑ k : Fin 6, u k • skyFrame F γ P T R e φc x k a b z i) =
            (Gc i₀ i w₀).mulVec ((trFrameMat (F y₀))⁻¹.mulVec ((P x k₀ τ₀).mulVec u)) := by
        intro u
        have hSingle : (∑ k : Fin 6, u k • (Pi.single k (1 : ℂ) : Fin 6 → ℂ)) = u := by
          ext m
          simp [Finset.sum_apply, Pi.single_apply]
        calc (∑ k : Fin 6, u k • skyFrame F γ P T R e φc x k a b z i)
            = (Gc i₀ i w₀).mulVec ((trFrameMat (F y₀))⁻¹.mulVec
                ((P x k₀ τ₀).mulVec (∑ k : Fin 6, u k • Pi.single k 1))) := by
                  rw [mulVec_finset_sum_p81, mulVec_finset_sum_p81, mulVec_finset_sum_p81]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp only [skyFrame, tractorFrameVec, Matrix.mulVec_smul, Gc, c₀, ζ₀, i₀, br, w₀,
                    τ₀, k₀, y₀]
          _ = _ := by rw [hSingle]
      have hDetFy₀ : (trFrameMat (F y₀)).det ≠ 0 :=
        (hFrameMat (g y₀) (F y₀) hFy₀Orth).2
      have hInvFy₀ : (trFrameMat (F y₀))⁻¹ * trFrameMat (F y₀) = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDetFy₀)
      have hUnframe : ∀ w : Point,
          (trFrameMat (F y₀))⁻¹.mulVec (trTheta ((F y₀).mulVec w)) = trTheta w := by
        intro w
        calc (trFrameMat (F y₀))⁻¹.mulVec (trTheta ((F y₀).mulVec w))
            = (trFrameMat (F y₀))⁻¹.mulVec ((trFrameMat (F y₀)).mulVec (trTheta w)) := by
                rw [trFrameMat_mulVec_p81, trFrame_trTheta_p81]
          _ = ((trFrameMat (F y₀))⁻¹ * trFrameMat (F y₀)).mulVec (trTheta w) := by
                rw [Matrix.mulVec_mulVec]
          _ = trTheta w := by rw [hInvFy₀, Matrix.one_mulVec]
      have hw₀Ov : w₀ ∈ Oc i₀ i := hIn
      have hTransT : (Gc i₀ i w₀).mulVec (Tc i₀ w₀) =
          (cc i₀ i w₀)⁻¹ • Tc i (φc i₀ i w₀) :=
        hTransTheta Λ g F γ P ρ₀ R K T R T (Bool × Bool) e φc hFlow hTrans
          hRpos le_rfl h3RT le_rfl hHitT i₀ i w₀ hw₀Ov
      have hStepK0 :
          (∑ k : Fin 6, trTheta k₀ k • skyFrame F γ P T R e φc x k a b z i) =
            (s₀ * hitSpeed F γ T e φc i₀ i w₀) • Tc i (atlasCoord φc (Qc x a b z) i) := by
        rw [hSumSky (trTheta k₀), hNullTr.2.1, hHit.2.2, trTheta_smul_p81, Matrix.mulVec_smul,
          Matrix.mulVec_smul]
        have hUnf : (trFrameMat (F y₀))⁻¹.mulVec (trTheta (canonDir F c₀ w₀)) = Tc i₀ w₀ := by
          dsimp only [canonDir, Tc, tractorT]
          rw [hUnframe (nullDir c₀ (hitDir w₀))]
          rfl
        rw [hUnf, hTransT]
        have hccInv : (cc i₀ i w₀)⁻¹ = hitSpeed F γ T e φc i₀ i w₀ := inv_inv _
        rw [hccInv, smul_smul]
        rfl
      have hkFullEq : kFull = skyMult z • k₀ := by
        dsimp only [kFull, k₀]
        rw [nullDir_eq_skyMult_smul_p81 a b z, Matrix.mulVec_smul]
      have hTwNZ : skyTwist F γ T R e φc x a b z i ≠ 0 :=
        (hTwist g F γ ρ₀ R K T R T (Bool × Bool) e φc hFlow hRpos le_rfl h3RT le_rfl
          hHitT x hx').2 a b z i hIn
      have hTcEq :
          Tc i (atlasCoord φc (Qc x a b z) i) =
            skyTwist F γ T R e φc x a b z i •
              (∑ k : Fin 6, trTheta kFull k • skyFrame F γ P T R e φc x k a b z i) := by
        have hSumFull :
            (∑ k : Fin 6, trTheta kFull k • skyFrame F γ P T R e φc x k a b z i) =
              (skyTwist F γ T R e φc x a b z i)⁻¹ • Tc i (atlasCoord φc (Qc x a b z) i) := by
          have hPullSc :
              (∑ k : Fin 6, trTheta kFull k • skyFrame F γ P T R e φc x k a b z i) =
                skyMult z • (∑ k : Fin 6, trTheta k₀ k • skyFrame F γ P T R e φc x k a b z i) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hkFullEq, trTheta_smul_p81, Pi.smul_apply, smul_eq_mul, mul_smul]
          rw [hPullSc, hStepK0, smul_smul]
          congr 1
          dsimp only [skyTwist, skyFamily, br, c₀, ζ₀, i₀, w₀, s₀]
          rw [inv_inv, mul_assoc]
        rw [hSumFull, smul_smul, mul_inv_cancel₀ hTwNZ, one_smul]
      have hGram : ∀ k l : Fin 6,
          bundleForm (Hc i (atlasCoord φc (Qc x a b z) i))
            (skyFrame F γ P T R e φc x k a b z i)
            (skyFrame F γ P T R e φc x l a b z i) = trFormMatAt (g x) k l := by
        intro k l
        exact ((hFrAll x hx').2.2.2 a b z i hIn).2.2.2.2.1 k l |>.symm
      rw [hTcEq, bundleForm_smul_left_p81, bundleForm_sum_left_p81]
      have hInner :
          (∑ k : Fin 6,
            bundleForm (Hc i (atlasCoord φc (Qc x a b z) i))
              (trTheta kFull k • skyFrame F γ P T R e φc x k a b z i)
              (∑ l : Fin 6, trTheta v l • skyFrame F γ P T R e φc x l a b z i)) =
            metricPair (g x) kFull v := by
        calc (∑ k : Fin 6,
              bundleForm (Hc i (atlasCoord φc (Qc x a b z) i))
                (trTheta kFull k • skyFrame F γ P T R e φc x k a b z i)
                (∑ l : Fin 6, trTheta v l • skyFrame F γ P T R e φc x l a b z i))
            = ∑ k : Fin 6, trTheta kFull k *
                (∑ l : Fin 6, trFormMatAt (g x) k l * trTheta v l) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [bundleForm_smul_left_p81, bundleForm_sum_right_p81]
                  congr 1
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [bundleForm_smul_right_p81, hGram k l, mul_comm]
          _ = bundleForm (trFormMatAt (g x)) (trTheta kFull) (trTheta v) := by
                simp only [bundleForm, Matrix.mulVec, dotProduct]
          _ = trFormAt (g x) (trTheta kFull) (trTheta v) :=
                bundleForm_trFormMatAt_p81 (g x) (trTheta kFull) (trTheta v)
          _ = metricPair (g x) kFull v := trFormAt_trTheta_p81 (g x) kFull v
      rw [hInner]
      exact (hKod g F γ ρ₀ R K T R T (Bool × Bool) e φc hFlow hRpos le_rfl h3RT le_rfl hHitT
        x hx' v a b z i hIn).symm
  refine ⟨Sc, F, γ, P, R, T, rfl, hRayObj, hCanOf, hDualCan, ?_⟩
  intro i j w hw
  exact hTransTheta Λ g F γ P ρ₀ R K T R T (Bool × Bool) e φc hFlow hTrans
    hRpos le_rfl h3RT le_rfl hHitT i j w hw

/-! ### Part 5: Clause (2) — Existence (central-sky saturated) and germ uniqueness -/

private theorem contactDual_exists_p81
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hRecog : T_4_3_ray_recognition)
    (hContactSc : T_4_3_ray_contact_scalars)
    (hAtlasChart : T_4_2_ray_atlas_chart)
    (hCanon : T_4_2_ray_canonical)
    (hSkyInc : T_4_2_sky_incidence_core)
    (hBundle : T_4_2_tractor_bundle_core)
    (hFrame : T_4_2_ray_frame_core)
    (hTwistSec : T_4_2_ray_twist_section)
    (hNormal : T_4_2_tractor_normal_core)
    (hRulings : T_4_2_ray_rulings)
    (hBranch : T_4_2_sky_branch)
    (hKod : T_4_2_sky_kodaira)
    (hTwist : T_4_2_sky_twist)
    (hTransTheta : T_4_2_ray_transition_theta)
    (hTransNull : T_4_2_tractor_transport_null)
    (hFrameMat : T_4_2_tractor_frame_matrix)
    (Λ : ℂ) (ι : Type) (hι : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT Λ S) :
    ∃ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsContactDualTranslation S V Tcal ∧
      match S with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 a b z₀) i →
          atlasCoord φ (Q 0 a b z₀) i ∈ V i := by
  have : Fintype ι := hι
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  have hA : IsHoloAtlas 5 U O φ := hS.1.1.1
  have hC : IsHoloContact U O φ α c := hS.1.1.2.1
  obtain ⟨WholS, hWholSMem, hHolQS⟩ := hS.1.1.2.2.1
  have hBndS : IsHoloBundle U O φ 6 G := hS.1.2.1
  have hQuadS : IsBundleQuadForm U O φ G H := hS.1.2.2.1
  have hAffS : IsAffineLineSubbundle U O φ G Y T := hS.1.2.2.2.2.1
  obtain ⟨g, hgRec, hgEin⟩ := (hRecog Λ ι hι _ hS).1.1
  obtain ⟨Sc, Fc, γc, Pc, Rc, Tc, hScEq, hScObj, hScCan, hScDual, hScTransT⟩ :=
    canonical_model_contactDual_p81 hPull hCanon hSkyInc hBundle hFrame hTwistSec hNormal
      hRulings hBranch hKod hTwist hTransTheta hTransNull hFrameMat Λ g hgEin
  obtain ⟨hc, hComp, _⟩ :=
    (hRecog Λ ι hι _ hS).2.1 g hgRec (Bool × Bool) inferInstance Sc hScObj hScCan
  rcases hc with ⟨ψc, Vc, Vc', fc, fc', Bc⟩
  let e : (Bool × Bool) ≃ (Bool × Bool) := Equiv.refl (Bool × Bool)
  let Uc : (Bool × Bool) → Set (Fin 5 → ℂ) := fun j => canonChart Rc j
  let Oc : (Bool × Bool) → (Bool × Bool) → Set (Fin 5 → ℂ) :=
    fun j₁ j₂ => hitOverlap Fc γc Tc Rc j₁ j₂
  let φc := hitTransition Fc γc Tc Rc e
  let αc := hilbertForm g Fc e
  let cc := hitContactScale Fc γc Tc e φc
  let Qc := skyFamily Fc γc Tc Rc e
  let Gc := tractorTransition Fc γc Pc Tc e φc
  let Hc : (Bool × Bool) → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ := tractorChartForm
  let Ic : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ) := tractorI Λ
  let Yc : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ) := tractorY
  let Tcan : (Bool × Bool) → (Fin 5 → ℂ) → (Fin 6 → ℂ) := tractorT e
  have hScDef : Sc = (Uc, Oc, φc, αc, cc, Qc, Gc, Hc, Ic, Yc, Tcan) := hScEq
  rw [hScDef] at hScObj hScDual hComp
  have hAc : IsHoloAtlas 5 Uc Oc φc := hScObj.1.1.1
  have hCc : IsHoloContact Uc Oc φc αc cc := hScObj.1.1.2.1
  have hBndC : IsHoloBundle Uc Oc φc 6 Gc := hScObj.1.2.1
  have hVcNbhd : IsAtlasNbhd U O φ Vc {p | ∃ a b z, p = Q 0 a b z} := hComp.2.2.2.1
  have hfcMap : IsAtlasMapOn O φ Oc φc Vc fc := hComp.2.2.2.2.2.1
  have hfcCont : ∀ (i : ι) (y : Fin 5 → ℂ) (j : Bool × Bool),
      y ∈ Vc i → AtlasInChart Oc (fc (i, y)) j →
      ∃ μ : ℂ, μ ≠ 0 ∧ ∀ w,
        αc j (atlasCoord φc (fc (i, y)) j)
          (fderiv ℂ (fun y' => atlasCoord φc (fc (i, y')) j) y w) = μ * α i y w :=
    hComp.2.2.2.2.2.2.2.2.2.1
  have hScalAll := hContactSc ι (Bool × Bool) U O φ α c Uc Oc φc αc cc Vc fc
    hA hC hAc hCc hVcNbhd.1 hfcMap hfcCont
  let D : ι → (Bool × Bool) → Set (Fin 5 → ℂ) := fun i j =>
    {y | y ∈ Vc i ∧ AtlasInChart Oc (fc (i, y)) j}
  let K : ι → (Bool × Bool) → (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun i j y =>
    atlasCoord φc (fc (i, y)) j
  have hD_open : ∀ i j, IsOpen (D i j) := fun i j => (hScalAll i j).1
  choose d hdDiff hdProp _ using fun i j => (hScalAll i j).2
  let slot : (Bool × Bool) → Fin 6 := fun j => trIdx (p1Hat (e j).1, p1Hat (e j).2)
  have hTslot : ∀ j w, Tcan j w (slot j) = 1 := fun j w => tractorT_slot_eq_one_p81 e j w
  have hBmulT : ∀ i j, ∀ y ∈ D i j,
      ((Bc i j y).mulVec (T i y)) (slot j) ≠ 0 ∧
      (Bc i j y).mulVec (T i y) =
        (((Bc i j y).mulVec (T i y)) (slot j)) • Tcan j (K i j y) := by
    intro i j y hy
    obtain ⟨eVal, heNZ, heEq⟩ :=
      (hComp.2.2.2.2.2.2.2.2.2.2.2.2.2 i j y hy.1 hy.2).2.2.2.1
    have hAt : ((Bc i j y).mulVec (T i y)) (slot j) = eVal := by
      rw [heEq, Pi.smul_apply, hTslot j (K i j y), smul_eq_mul, mul_one]
    rw [hAt]
    exact ⟨heNZ, heEq⟩
  let rLoc : ι → (Bool × Bool) → (Fin 5 → ℂ) → ℂ := fun i j y =>
    (d i j y * ((Bc i j y).mulVec (T i y)) (slot j))⁻¹
  have hrLoc_ne : ∀ i j, ∀ y ∈ D i j, rLoc i j y ≠ 0 := fun i j y hy =>
    inv_ne_zero (mul_ne_zero (hdProp i j y hy).1 (hBmulT i j y hy).1)
  have hrLoc_eq : ∀ i j, ∀ y ∈ D i j,
      (Bc i j y).mulVec (rLoc i j y • T i y) = (d i j y)⁻¹ • Tcan j (K i j y) := by
    intro i j y hy
    have hE := hBmulT i j y hy
    rw [Matrix.mulVec_smul, hE.2, smul_smul]
    congr 1
    dsimp only [rLoc]
    rw [mul_inv_rev, mul_comm _ (d i j y)⁻¹, mul_assoc, inv_mul_cancel₀ hE.1, mul_one]
  have hrLoc_diff : ∀ i j, DifferentiableOn ℂ (rLoc i j) (D i j) := by
    intro i j
    have hBdiff : ∀ a b, DifferentiableOn ℂ (fun y => Bc i j y a b) (D i j) :=
      fun a b => hComp.2.2.2.2.2.2.2.2.2.2.2.1 i j a b
    have hTdiff : DifferentiableOn ℂ (T i) (D i j) :=
      (hAffS.1 i).2.mono fun y hy => (hVcNbhd.1 i).2 hy.1
    have hCoord : DifferentiableOn ℂ (fun y => ((Bc i j y).mulVec (T i y)) (slot j)) (D i j) :=
      differentiableOn_mulVec_coord_p81 hBdiff hTdiff (slot j)
    exact differentiableOn_inv_p81 ((hdDiff i j).mul hCoord) fun y hy =>
      mul_ne_zero (hdProp i j y hy).1 (hBmulT i j y hy).1
  have hrLoc_agree : ∀ i j j', ∀ y ∈ D i j, y ∈ D i j' → rLoc i j y = rLoc i j' y := by
    intro i j j' y hyj hyj'
    have hOv : K i j y ∈ Oc j j' ∧ φc j j' (K i j y) = K i j' y :=
      atlasCoord_overlap_p81 hAc hyj.2 hyj'.2
    obtain ⟨j₀, hj₀Hol⟩ := hfcMap.2 (i, y) hyj.1
    have hHolJ : IsAtlasHolAt Oc φc (fun w => fc (i, w)) y j :=
      (hAtlasChart (Fin 5 → ℂ) (Bool × Bool) 5 Uc Oc φc (fun w => fc (i, w)) y j j₀ hAc hj₀Hol
        hyj.2).1
    have hEvK : ∀ᶠ w in 𝓝 y, K i j' w = φc j j' (K i j w) :=
      (hAtlasChart (Fin 5 → ℂ) (Bool × Bool) 5 Uc Oc φc (fun w => fc (i, w)) y j' j hAc hHolJ
        hyj'.2).2
    have hφcD : DifferentiableAt ℂ (φc j j') (K i j y) :=
      (hAc.2.2.2.1 j j' _ hOv.1).differentiableAt ((hAc.2.1 j j').1.mem_nhds hOv.1)
    have hFderivK : fderiv ℂ (K i j') y = (fderiv ℂ (φc j j') (K i j y)).comp (fderiv ℂ (K i j) y) := by
      have h1 : fderiv ℂ (K i j') y = fderiv ℂ ((φc j j') ∘ (K i j)) y :=
        Filter.EventuallyEq.fderiv_eq hEvK
      rw [h1]
      exact fderiv_comp y hφcD hHolJ.2
    have hαNZ : α i y ≠ 0 := hC.2.2.1 i y ((hVcNbhd.1 i).2 hyj.1)
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, α i y w₀ ≠ 0 := by
      by_contra h
      apply hαNZ
      ext w
      by_contra hw
      exact h ⟨w, hw⟩
    have hdRel : d i j' y = cc j j' (K i j y) * d i j y := by
      apply mul_right_cancel₀ hw₀
      have hLHS : αc j' (K i j' y) (fderiv ℂ (K i j') y w₀) = d i j' y * α i y w₀ :=
        (hdProp i j' y hyj').2 w₀
      have hRHS : αc j (K i j y) (fderiv ℂ (K i j) y w₀) = d i j y * α i y w₀ :=
        (hdProp i j y hyj).2 w₀
      have hCont := hCc.2.2.2.2 j j' (K i j y) hOv.1 (fderiv ℂ (K i j) y w₀)
      rw [← hLHS, hFderivK, ContinuousLinearMap.comp_apply, ← hOv.2, hCont, hRHS, mul_assoc]
    have hSameSelf : AtlasSame O φ (i, y) (i, y) :=
      atlasSame_refl_p81 hA ((hVcNbhd.1 i).2 hyj.1)
    have hCompat : Bc i j' y * G i i y = Gc j j' (K i j y) * Bc i j y :=
      hComp.2.2.2.2.2.2.2.2.2.2.2.2.1 i i j j' y y hyj.1 hyj.1 hSameSelf hyj.2 hyj'.2
    rw [hBndS.2.1 i y ((hVcNbhd.1 i).2 hyj.1), Matrix.mul_one] at hCompat
    have hBtrans : (Bc i j' y).mulVec (T i y) =
        ((cc j j' (K i j y))⁻¹ * ((Bc i j y).mulVec (T i y)) (slot j)) • Tcan j' (K i j' y) := by
      calc (Bc i j' y).mulVec (T i y)
          = (Gc j j' (K i j y)).mulVec ((Bc i j y).mulVec (T i y)) := by
              rw [hCompat, Matrix.mulVec_mulVec]
        _ = ((Bc i j y).mulVec (T i y)) (slot j) •
              (Gc j j' (K i j y)).mulVec (Tcan j (K i j y)) := by
              conv_lhs => rw [(hBmulT i j y hyj).2, Matrix.mulVec_smul]
        _ = ((Bc i j y).mulVec (T i y)) (slot j) •
              ((cc j j' (K i j y))⁻¹ • Tcan j' (φc j j' (K i j y))) := by
              rw [hScTransT j j' (K i j y) hOv.1]
        _ = ((cc j j' (K i j y))⁻¹ * ((Bc i j y).mulVec (T i y)) (slot j)) • Tcan j' (K i j' y) := by
              rw [hOv.2, smul_smul, mul_comm]
    have hSlotEq : ((Bc i j' y).mulVec (T i y)) (slot j') =
        (cc j j' (K i j y))⁻¹ * ((Bc i j y).mulVec (T i y)) (slot j) := by
      rw [hBtrans, Pi.smul_apply, hTslot j' (K i j' y), smul_eq_mul, mul_one]
    have hccNZ : cc j j' (K i j y) ≠ 0 := lineBundle_ne_zero_p81 hAc hCc.1 hOv.1
    dsimp only [rLoc]
    rw [hdRel, hSlotEq]
    congr 1
    field_simp [hccNZ]
  have hCover : ∀ i, ∀ y ∈ Vc i, ∃ j : Bool × Bool, y ∈ D i j := by
    intro i y hy
    obtain ⟨j, hjIn, _⟩ := hfcMap.2 (i, y) hy
    exact ⟨j, hy, hjIn.self_of_nhds⟩
  open Classical in
  let r : ι → (Fin 5 → ℂ) → ℂ := fun i y =>
    if h : ∃ j : Bool × Bool, y ∈ D i j then rLoc i (Classical.choose h) y else 0
  have hr_eq : ∀ i j, ∀ y ∈ D i j, r i y = rLoc i j y := by
    intro i j y hy
    have hex : ∃ j' : Bool × Bool, y ∈ D i j' := ⟨j, hy⟩
    dsimp only [r]
    simp only [hex, ↓reduceDIte]
    exact hrLoc_agree i (Classical.choose hex) j y (Classical.choose_spec hex) hy
  have hr_diff : ∀ i, DifferentiableOn ℂ (r i) (Vc i) := by
    intro i y hy
    obtain ⟨j, hyj⟩ := hCover i y hy
    have hEv : r i =ᶠ[𝓝 y] rLoc i j := by
      filter_upwards [(hD_open i j).mem_nhds hyj] with w hw
      exact hr_eq i j w hw
    have hAt : DifferentiableAt ℂ (rLoc i j) y :=
      (hrLoc_diff i j y hyj).differentiableAt ((hD_open i j).mem_nhds hyj)
    exact (hAt.congr_of_eventuallyEq hEv).differentiableWithinAt
  have hr_ne : ∀ i, ∀ y ∈ Vc i, r i y ≠ 0 := by
    intro i y hy
    obtain ⟨j, hyj⟩ := hCover i y hy
    rw [hr_eq i j y hyj]
    exact hrLoc_ne i j y hyj
  let Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ) := fun i y => r i y • T i y
  have hPairVc :
      ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
        (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
        (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
        (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart O (Q x a b z) i →
          atlasCoord φ (Q x a b z) i ∈ Vc i →
          ∀ v : MPt,
            bundleForm (H i (atlasCoord φ (Q x a b z) i))
              (Tcal i (atlasCoord φ (Q x a b z) i))
              (∑ k, rayTheta A ξ x v k • E x k a b z i) =
            skyKod φ α Q x v a b z i := by
    intro E A ιI ξ Hm hFr
    obtain ⟨Ec, Ac, ιIc, ξc, Hmc, hFrcBoth, _⟩ := hScObj.2.1
    have hFrc : ∀ᶠ x in 𝓝 (0 : MPt),
        IsRayFrameAt Oc φc Qc Gc Hc Ic Yc Tcan Ec Ac ιIc ξc Hmc x := by
      filter_upwards [hFrcBoth] with x hx; exact hx.1
    have hScDualFr := hScDual.2.2 Ec Ac ιIc ξc Hmc hFrc
    have hψCont : ContinuousAt ψc 0 := hComp.1.continuousAt
    have hScDualPull : ∀ᶠ x in 𝓝 (0 : MPt),
        ∀ (a b : Bool) (z : ℂ × ℂ) (j : Bool × Bool),
          AtlasInChart Oc (Qc (ψc x) a b z) j → atlasCoord φc (Qc (ψc x) a b z) j ∈ Uc j →
          ∀ v : MPt,
            bundleForm (Hc j (atlasCoord φc (Qc (ψc x) a b z) j))
              (Tcan j (atlasCoord φc (Qc (ψc x) a b z) j))
              (∑ k, rayTheta Ac ξc (ψc x) v k • Ec (ψc x) k a b z j) =
            skyKod φc αc Qc (ψc x) v a b z j :=
      hψCont.eventually (by rw [hComp.2.1]; exact hScDualFr)
    have hPullAll : ∀ᶠ x in 𝓝 (0 : MPt),
        ∀ (i : ι) (j : Bool × Bool) (a b : Bool) (z : ℂ × ℂ),
          AtlasInChart O (Q x a b z) i →
          atlasCoord φ (Q x a b z) i ∈ Vc i →
          AtlasInChart Oc (fc (i, atlasCoord φ (Q x a b z) i)) j →
          ∃ (a' b' : Bool) (z' : ℂ × ℂ),
            AtlasSame Oc φc (fc (i, atlasCoord φ (Q x a b z) i)) (Qc (ψc x) a' b' z') ∧
            AtlasInChart Oc (Qc (ψc x) a' b' z') j ∧
            (Bc i j (atlasCoord φ (Q x a b z) i)).mulVec (∑ k, ξ x k • E x k a b z i) =
              (∑ k, ξc (ψc x) k • Ec (ψc x) k a' b' z' j) ∧
            (∀ v : MPt,
              (Bc i j (atlasCoord φ (Q x a b z) i)).mulVec
                  (∑ k, rayTheta A ξ x v k • E x k a b z i) =
                (∑ k, rayTheta Ac ξc (ψc x) (fderiv ℂ ψc x v) k • Ec (ψc x) k a' b' z' j)) ∧
            ∀ v : MPt,
              skyKod φc αc Qc (ψc x) (fderiv ℂ ψc x v) a' b' z' j =
                d i j (atlasCoord φ (Q x a b z) i) * skyKod φ α Q x v a b z i := by
      have hEach : ∀ p : ι × (Bool × Bool), ∀ᶠ x in 𝓝 (0 : MPt),
          ∀ (a b : Bool) (z : ℂ × ℂ),
            AtlasInChart O (Q x a b z) p.1 →
            atlasCoord φ (Q x a b z) p.1 ∈ Vc p.1 →
            AtlasInChart Oc (fc (p.1, atlasCoord φ (Q x a b z) p.1)) p.2 →
            ∃ (a' b' : Bool) (z' : ℂ × ℂ),
              AtlasSame Oc φc (fc (p.1, atlasCoord φ (Q x a b z) p.1)) (Qc (ψc x) a' b' z') ∧
              AtlasInChart Oc (Qc (ψc x) a' b' z') p.2 ∧
              (Bc p.1 p.2 (atlasCoord φ (Q x a b z) p.1)).mulVec (∑ k, ξ x k • E x k a b z p.1) =
                (∑ k, ξc (ψc x) k • Ec (ψc x) k a' b' z' p.2) ∧
              (∀ v : MPt,
                (Bc p.1 p.2 (atlasCoord φ (Q x a b z) p.1)).mulVec
                    (∑ k, rayTheta A ξ x v k • E x k a b z p.1) =
                  (∑ k, rayTheta Ac ξc (ψc x) (fderiv ℂ ψc x v) k • Ec (ψc x) k a' b' z' p.2)) ∧
              ∀ v : MPt,
                skyKod φc αc Qc (ψc x) (fderiv ℂ ψc x v) a' b' z' p.2 =
                  d p.1 p.2 (atlasCoord φ (Q x a b z) p.1) * skyKod φ α Q x v a b z p.1 := by
        intro ⟨i, j⟩
        exact hPull.2 Λ ι (Bool × Bool) _ _ _ hS hScObj hComp E A ιI ξ Hm Ec Ac ιIc ξc Hmc
          hFr hFrc i j (d i j) (fun y hy1 hy2 => hdProp i j y ⟨hy1, hy2⟩)
      have hFin := Filter.eventually_all.mpr hEach
      filter_upwards [hFin] with x hx i j
      exact hx (i, j)
    filter_upwards [hScDualPull, hPullAll] with x hxDual hxPull
    intro a b z i hIn hyVc v
    let y := atlasCoord φ (Q x a b z) i
    obtain ⟨j, hyj⟩ := hCover i y hyVc
    obtain ⟨a', b', z', hSameF, hInJ, _, hPushTheta, hPushKod⟩ :=
      hxPull i j a b z hIn hyVc hyj.2
    have hCoordEq : atlasCoord φc (Qc (ψc x) a' b' z') j = K i j y :=
      (atlasInChart_of_atlasSame_p81 hAc hSameF hInJ).2.symm
    have hInUc : atlasCoord φc (Qc (ψc x) a' b' z') j ∈ Uc j :=
      atlasCoord_mem_chart_p81 hAc hInJ
    have hHconj : (Bc i j y).transpose * Hc j (K i j y) * Bc i j y = H i y :=
      (hComp.2.2.2.2.2.2.2.2.2.2.2.2.2 i j y hyVc hyj.2).1
    have hBTcal : (Bc i j y).mulVec (Tcal i y) = (d i j y)⁻¹ • Tcan j (K i j y) := by
      dsimp only [Tcal]
      rw [hr_eq i j y hyj]
      exact hrLoc_eq i j y hyj
    have hdNZ : d i j y ≠ 0 := (hdProp i j y hyj).1
    calc bundleForm (H i y) (Tcal i y) (∑ k, rayTheta A ξ x v k • E x k a b z i)
        = bundleForm ((Bc i j y).transpose * Hc j (K i j y) * Bc i j y) (Tcal i y)
            (∑ k, rayTheta A ξ x v k • E x k a b z i) := by rw [hHconj]
      _ = bundleForm (Hc j (K i j y)) ((Bc i j y).mulVec (Tcal i y))
            ((Bc i j y).mulVec (∑ k, rayTheta A ξ x v k • E x k a b z i)) :=
            bundleForm_conj_p81 _ _ _ _
      _ = (d i j y)⁻¹ * bundleForm (Hc j (K i j y)) (Tcan j (K i j y))
            (∑ k, rayTheta Ac ξc (ψc x) (fderiv ℂ ψc x v) k • Ec (ψc x) k a' b' z' j) := by
            rw [hBTcal, hPushTheta v, bundleForm_smul_left_p81]
      _ = (d i j y)⁻¹ * skyKod φc αc Qc (ψc x) (fderiv ℂ ψc x v) a' b' z' j := by
            congr 1
            rw [← hCoordEq]
            exact hxDual a' b' z' j hInJ hInUc (fderiv ℂ ψc x v)
      _ = (d i j y)⁻¹ * (d i j y * skyKod φ α Q x v a b z i) := by rw [hPushKod v]
      _ = skyKod φ α Q x v a b z i := by rw [← mul_assoc, inv_mul_cancel₀ hdNZ, one_mul]
  -- Saturate `(Vc, Tcal)` across all charts overlapping `Vc` via cocycle transport.
  have hTcalTrans : ∀ (k k' : ι) (yk : Fin 5 → ℂ),
      yk ∈ Vc k → yk ∈ O k k' → φ k k' yk ∈ Vc k' →
      (G k k' yk).mulVec (Tcal k yk) = (c k k' yk)⁻¹ • Tcal k' (φ k k' yk) := by
    intro k k' yk hykVc hykO hyk'Vc
    let yk' := φ k k' yk
    obtain ⟨j, hykj⟩ := hCover k yk hykVc
    have hSameK : AtlasSame O φ (k, yk) (k', yk') := ⟨hykO, rfl⟩
    have hSameFc : AtlasSame Oc φc (fc (k, yk)) (fc (k', yk')) :=
      hfcMap.1 (k, yk) (k', yk') hykVc hyk'Vc hSameK
    have hInK'j := atlasInChart_of_atlasSame_p81 hAc (atlasSame_symm_p81 hAc hSameFc) hykj.2
    have hyk'j : yk' ∈ D k' j := ⟨hyk'Vc, hInK'j.1⟩
    have hKeq : K k' j yk' = K k j yk := hInK'j.2
    have hφCont : ContinuousAt (φ k k') yk :=
      (hA.2.2.2.1 k k').continuousOn.continuousAt ((hA.2.1 k k').1.mem_nhds hykO)
    have hEvK : ∀ᶠ w in 𝓝 yk, K k j w = K k' j (φ k k' w) := by
      filter_upwards [(hA.2.1 k k').1.mem_nhds hykO, (hD_open k j).mem_nhds hykj,
        hφCont.eventually ((hD_open k' j).mem_nhds hyk'j)] with w hwO hwk hwk'
      have hSw : AtlasSame Oc φc (fc (k, w)) (fc (k', φ k k' w)) :=
        hfcMap.1 (k, w) (k', φ k k' w) hwk.1 hwk'.1 ⟨hwO, rfl⟩
      exact (atlasInChart_of_atlasSame_p81 hAc hSw hwk'.2).2
    obtain ⟨j₀, hj₀Hol⟩ := hfcMap.2 (k', yk') hyk'Vc
    have hKD' : DifferentiableAt ℂ (K k' j) yk' :=
      (hAtlasChart (Fin 5 → ℂ) (Bool × Bool) 5 Uc Oc φc (fun w => fc (k', w)) yk' j j₀
        hAc hj₀Hol hyk'j.2).1.2
    have hφD : DifferentiableAt ℂ (φ k k') yk :=
      (hA.2.2.2.1 k k' yk hykO).differentiableAt ((hA.2.1 k k').1.mem_nhds hykO)
    have hFderivK : fderiv ℂ (K k j) yk = (fderiv ℂ (K k' j) yk').comp (fderiv ℂ (φ k k') yk) := by
      have h1 : fderiv ℂ (K k j) yk = fderiv ℂ ((K k' j) ∘ (φ k k')) yk :=
        Filter.EventuallyEq.fderiv_eq hEvK
      rw [h1]
      exact fderiv_comp yk hKD' hφD
    have hαNZ : α k yk ≠ 0 := hC.2.2.1 k yk ((hVcNbhd.1 k).2 hykVc)
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, α k yk w₀ ≠ 0 := by
      by_contra h
      apply hαNZ
      ext w
      by_contra hw
      exact h ⟨w, hw⟩
    have hdRel : d k j yk = d k' j yk' * c k k' yk := by
      apply mul_right_cancel₀ hw₀
      have hL : αc j (K k j yk) (fderiv ℂ (K k j) yk w₀) = d k j yk * α k yk w₀ :=
        (hdProp k j yk hykj).2 w₀
      have hR : αc j (K k' j yk') (fderiv ℂ (K k' j) yk' (fderiv ℂ (φ k k') yk w₀)) =
          d k' j yk' * α k' yk' (fderiv ℂ (φ k k') yk w₀) :=
        (hdProp k' j yk' hyk'j).2 (fderiv ℂ (φ k k') yk w₀)
      have hCont := hC.2.2.2.2 k k' yk hykO w₀
      rw [← hL, hFderivK, ContinuousLinearMap.comp_apply, ← hKeq, hR, hCont, mul_assoc]
    have hCompat : Bc k' j yk' * G k k' yk = Bc k j yk := by
      have hC0 := hComp.2.2.2.2.2.2.2.2.2.2.2.2.1 k k' j j yk yk' hykVc hyk'Vc hSameK
        hykj.2 hyk'j.2
      have hKmem : K k j yk ∈ Uc j := atlasCoord_mem_chart_p81 hAc hykj.2
      rw [hBndC.2.1 j _ hKmem, Matrix.one_mul] at hC0
      exact hC0
    have hBdet : (Bc k' j yk').det ≠ 0 :=
      (hComp.2.2.2.2.2.2.2.2.2.2.2.2.2 k' j yk' hyk'Vc hyk'j.2).2.1
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hBdet))
    have h1 : (Bc k j yk).mulVec (Tcal k yk) = (d k j yk)⁻¹ • Tcan j (K k j yk) := by
      dsimp only [Tcal]; rw [hr_eq k j yk hykj]; exact hrLoc_eq k j yk hykj
    have h2 : (Bc k' j yk').mulVec (Tcal k' yk') = (d k' j yk')⁻¹ • Tcan j (K k' j yk') := by
      dsimp only [Tcal]; rw [hr_eq k' j yk' hyk'j]; exact hrLoc_eq k' j yk' hyk'j
    show (Bc k' j yk').mulVec ((G k k' yk).mulVec (Tcal k yk)) =
      (Bc k' j yk').mulVec ((c k k' yk)⁻¹ • Tcal k' yk')
    rw [Matrix.mulVec_mulVec, hCompat, h1, Matrix.mulVec_smul, h2, hKeq, hdRel, smul_smul,
      mul_inv_rev]
  let Wsat : ι → ι → Set (Fin 5 → ℂ) := fun i k => {y | y ∈ O i k ∧ φ i k y ∈ Vc k}
  have hWsat_open : ∀ i k, IsOpen (Wsat i k) := fun i k =>
    (hA.2.2.2.1 i k).continuousOn.isOpen_inter_preimage (hA.2.1 i k).1 (hVcNbhd.1 k).1
  let Vsat : ι → Set (Fin 5 → ℂ) := fun i => ⋃ k : ι, Wsat i k
  have hVsat_open : ∀ i, IsOpen (Vsat i) := fun i => isOpen_iUnion (hWsat_open i)
  have hVsat_sub : ∀ i, Vsat i ⊆ U i := by
    intro i y hy
    obtain ⟨k, hyWk⟩ := Set.mem_iUnion.mp hy
    exact (hA.2.1 i k).2 hyWk.1
  have hVc_sub_Vsat : ∀ i, Vc i ⊆ Vsat i := by
    intro i y hy
    refine Set.mem_iUnion.mpr ⟨i, ?_, ?_⟩
    · rw [(hA.2.2.1 i).1]; exact (hVcNbhd.1 i).2 hy
    · rw [(hA.2.2.1 i).2 y ((hVcNbhd.1 i).2 hy)]; exact hy
  have hVsatNbhd : IsAtlasNbhd U O φ Vsat {p | ∃ a b z, p = Q 0 a b z} :=
    ⟨fun i => ⟨hVsat_open i, hVsat_sub i⟩, fun p hp =>
      let ⟨q, hq, hqV⟩ := hVcNbhd.2 p hp
      ⟨q, hq, hVc_sub_Vsat q.1 hqV⟩⟩
  have hVsatSat : ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 a b z₀) i →
      atlasCoord φ (Q 0 a b z₀) i ∈ Vsat i := by
    intro a b z₀ i hIn
    obtain ⟨⟨k, yk⟩, hSame, hykV⟩ := hVcNbhd.2 (Q 0 a b z₀) ⟨a, b, z₀, rfl⟩
    have hInK : AtlasInChart O (Q 0 a b z₀) k := hSame.1
    have hEqK : atlasCoord φ (Q 0 a b z₀) k = yk := hSame.2
    have hOv := atlasCoord_overlap_p81 hA hIn hInK
    exact Set.mem_iUnion.mpr ⟨k, hOv.1, by rw [hOv.2, hEqK]; exact hykV⟩
  let TcalLoc : ι → ι → (Fin 5 → ℂ) → (Fin 6 → ℂ) := fun i k y =>
    (c i k y)⁻¹ • (G k i (φ i k y)).mulVec (Tcal k (φ i k y))
  have hTcalLoc_agree : ∀ i k k' y, y ∈ Wsat i k → y ∈ Wsat i k' →
      TcalLoc i k y = TcalLoc i k' y := by
    intro i k k' y hyk hyk'
    let yk := φ i k y
    let yk' := φ i k' y
    have hOv : yk ∈ O k k' ∧ φ k k' yk = yk' :=
      atlasCoord_overlap_p81 hA (p := (i, y)) hyk.1 hyk'.1
    have hCcoc : c k k' yk * c i k y = c i k' y := hC.1.2.2 i k k' y hyk.1 hOv.1
    have hGcoc : G k' i yk' * G k k' yk = G k i yk := by
      have h1 := hBndS.2.2 k k' i yk hOv.1 (by rw [hOv.2]; exact hA.2.2.2.2.1 i k' hyk'.1)
      rwa [hOv.2] at h1
    calc TcalLoc i k y
        = (c i k y)⁻¹ • (G k i yk).mulVec (Tcal k yk) := rfl
      _ = (c i k y)⁻¹ • (G k' i yk').mulVec ((G k k' yk).mulVec (Tcal k yk)) := by
            rw [← hGcoc, Matrix.mulVec_mulVec]
      _ = (c i k y)⁻¹ • (G k' i yk').mulVec ((c k k' yk)⁻¹ • Tcal k' yk') := by
            rw [hTcalTrans k k' yk hyk.2 hOv.1 (by rw [hOv.2]; exact hyk'.2), hOv.2]
      _ = ((c i k y)⁻¹ * (c k k' yk)⁻¹) • (G k' i yk').mulVec (Tcal k' yk') := by
            rw [Matrix.mulVec_smul, smul_smul]
      _ = (c i k' y)⁻¹ • (G k' i yk').mulVec (Tcal k' yk') := by
            rw [← mul_inv_rev, hCcoc]
  open Classical in
  let TcalSat : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ) := fun i y =>
    if h : ∃ k : ι, y ∈ Wsat i k then TcalLoc i (Classical.choose h) y else 0
  have hTcalSat_eq : ∀ i k y, y ∈ Wsat i k → TcalSat i y = TcalLoc i k y := by
    intro i k y hy
    have hex : ∃ k' : ι, y ∈ Wsat i k' := ⟨k, hy⟩
    dsimp only [TcalSat]
    simp only [hex, ↓reduceDIte]
    exact hTcalLoc_agree i (Classical.choose hex) k y (Classical.choose_spec hex) hy
  have hSatMul : ∀ i, ∀ y ∈ Vsat i, ∃ μ : ℂ, μ ≠ 0 ∧ TcalSat i y = μ • T i y := by
    intro i y hy
    obtain ⟨k, hyWk⟩ := Set.mem_iUnion.mp hy
    let yk := φ i k y
    have hOki : yk ∈ O k i := hA.2.2.2.2.1 i k hyWk.1
    have hφki : φ k i yk = y := hA.2.2.2.2.2.1 i k y hyWk.1
    obtain ⟨_, cT, hcTNZ, hGT, _⟩ := hAffS.2.2 k i yk hOki
    rw [hφki] at hGT
    have hcNZ : c i k y ≠ 0 := lineBundle_ne_zero_p81 hA hC.1 hyWk.1
    have hrNZ : r k yk ≠ 0 := hr_ne k yk hyWk.2
    refine ⟨(c i k y)⁻¹ * r k yk * cT, mul_ne_zero (mul_ne_zero (inv_ne_zero hcNZ) hrNZ) hcTNZ, ?_⟩
    rw [hTcalSat_eq i k y hyWk]
    dsimp only [TcalLoc, Tcal]
    rw [Matrix.mulVec_smul, hGT, smul_smul, smul_smul]
  open Classical in
  let rSat : ι → (Fin 5 → ℂ) → ℂ := fun i y =>
    if h : y ∈ Vsat i then Classical.choose (hSatMul i y h) else 0
  have hrSat_prop : ∀ i, ∀ y ∈ Vsat i, rSat i y ≠ 0 ∧ TcalSat i y = rSat i y • T i y := by
    intro i y hy
    dsimp only [rSat]
    simp only [hy, ↓reduceDIte]
    exact Classical.choose_spec (hSatMul i y hy)
  have hrSat_diff : ∀ i, DifferentiableOn ℂ (rSat i) (Vsat i) := by
    intro i y₀ hy₀
    obtain ⟨k, hy₀Wk⟩ := Set.mem_iUnion.mp hy₀
    have hT0NZ : T i y₀ ≠ 0 := hAffS.2.1 i y₀ (hVsat_sub i hy₀)
    obtain ⟨s₀, hs₀NZ⟩ : ∃ s₀ : Fin 6, T i y₀ s₀ ≠ 0 := by
      by_contra h
      apply hT0NZ
      ext s
      by_contra hs
      exact h ⟨s, hs⟩
    let U₀ : Set (Fin 5 → ℂ) := Wsat i k ∩ (U i ∩ (fun w => T i w s₀) ⁻¹' ({0}ᶜ))
    have hTCont : ContinuousOn (fun w => T i w s₀) (U i) :=
      (continuous_apply s₀).comp_continuousOn (hAffS.1 i).2.continuousOn
    have hU₀Open : IsOpen U₀ :=
      (hWsat_open i k).inter
        (hTCont.isOpen_inter_preimage (hA.1 i) isClosed_singleton.isOpen_compl)
    have hy₀U₀ : y₀ ∈ U₀ := ⟨hy₀Wk, hVsat_sub i hy₀, hs₀NZ⟩
    have hLocDiff : DifferentiableOn ℂ (fun w => TcalLoc i k w s₀) (Wsat i k) := by
      have hLocEq : (fun w => TcalLoc i k w s₀) =
          fun w => (c i k w)⁻¹ * (G k i (φ i k w)).mulVec (Tcal k (φ i k w)) s₀ := by
        ext w; simp [TcalLoc]
      rw [hLocEq]
      have hcInvDiff : DifferentiableOn ℂ (fun w => (c i k w)⁻¹) (Wsat i k) :=
        differentiableOn_inv_p81 ((hC.1.1 i k).mono fun _ hw => hw.1)
          fun _ hw => lineBundle_ne_zero_p81 hA hC.1 hw.1
      have hφDiff : DifferentiableOn ℂ (φ i k) (Wsat i k) :=
        (hA.2.2.2.1 i k).mono fun _ hw => hw.1
      have hGcomp : ∀ a b, DifferentiableOn ℂ (fun w => G k i (φ i k w) a b) (Wsat i k) :=
        fun a b => (hBndS.1 k i a b).comp hφDiff fun _ hw => hA.2.2.2.2.1 i k hw.1
      have hTcalComp : DifferentiableOn ℂ (fun w => Tcal k (φ i k w)) (Wsat i k) :=
        ((hr_diff k).comp hφDiff fun _ hw => hw.2).smul
          ((hAffS.1 k).2.comp hφDiff fun _ hw => (hVcNbhd.1 k).2 hw.2)
      exact hcInvDiff.mul (differentiableOn_mulVec_coord_p81 hGcomp hTcalComp s₀)
    have hTsDiff : DifferentiableOn ℂ (fun w => T i w s₀) U₀ := fun w hw =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) s₀).differentiableAt.comp_differentiableWithinAt
        w (((hAffS.1 i).2.mono fun _ hu => hu.2.1) w hw)
    have hDivDiff : DifferentiableOn ℂ (fun w => TcalLoc i k w s₀ / T i w s₀) U₀ :=
      differentiableOn_div_p81 (hLocDiff.mono Set.inter_subset_left) hTsDiff
        fun _ hw => hw.2.2
    have hEvR : rSat i =ᶠ[𝓝 y₀] fun w => TcalLoc i k w s₀ / T i w s₀ := by
      filter_upwards [hU₀Open.mem_nhds hy₀U₀] with w hw
      have hwV : w ∈ Vsat i := Set.mem_iUnion.mpr ⟨k, hw.1⟩
      have h1 := congrFun ((hrSat_prop i w hwV).2.symm.trans (hTcalSat_eq i k w hw.1)) s₀
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      exact (eq_div_iff hw.2.2).mpr h1
    have hAt : DifferentiableAt ℂ (fun w => TcalLoc i k w s₀ / T i w s₀) y₀ :=
      (hDivDiff y₀ hy₀U₀).differentiableAt (hU₀Open.mem_nhds hy₀U₀)
    exact (hAt.congr_of_eventuallyEq hEvR).differentiableWithinAt
  refine ⟨Vsat, TcalSat, ⟨hVsatNbhd, ⟨rSat, hrSat_diff, hrSat_prop⟩, ?_⟩, hVsatSat⟩
  intro E A ιI ξ Hm hFr
  filter_upwards [hWholSMem, hFr, hPairVc E A ιI ξ Hm hFr] with x hxWhol hxFr hxPairVc
  intro a b z i hIn hyVsat v
  let y := atlasCoord φ (Q x a b z) i
  obtain ⟨k, hyWk⟩ := Set.mem_iUnion.mp hyVsat
  let yk := φ i k y
  have hInK : AtlasInChart O (Q x a b z) k ∧ atlasCoord φ (Q x a b z) k = yk := by
    have h1 : AtlasSame O φ (Q x a b z) (i, y) := ⟨hIn, rfl⟩
    have h2 : AtlasSame O φ (i, y) (k, yk) := ⟨hyWk.1, rfl⟩
    have hTr := atlasSame_trans_p81 hA h1 h2
    exact ⟨hTr.1, hTr.2⟩
  have hOki : yk ∈ O k i := hA.2.2.2.2.1 i k hyWk.1
  have hφki : φ k i yk = y := hA.2.2.2.2.2.1 i k y hyWk.1
  have hGinv : G i k y * G k i yk = 1 := by
    have h1 := hBndS.2.2 k i k yk hOki (by rw [hφki]; exact hyWk.1)
    rwa [hφki, hBndS.2.1 k yk ((hVcNbhd.1 k).2 hyWk.2)] at h1
  have hGeθ : (G i k y).mulVec (∑ m, rayTheta A ξ x v m • E x m a b z i) =
      ∑ m, rayTheta A ξ x v m • E x m a b z k := by
    rw [mulVec_finset_sum_p81]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mulVec_smul]
    congr 1
    exact ((hxFr.1 m).2.1 a b z i k hIn hInK.1).symm
  have hKodCh : skyKod φ α Q x v a b z k = c i k y * skyKod φ α Q x v a b z i :=
    skyKod_chart_change_p81 hAtlasChart hA hC hHolQS hxWhol hIn hInK.1 v
  have hcNZ : c i k y ≠ 0 := lineBundle_ne_zero_p81 hA hC.1 hyWk.1
  calc bundleForm (H i y) (TcalSat i y) (∑ m, rayTheta A ξ x v m • E x m a b z i)
      = bundleForm ((G i k y).transpose * H k yk * G i k y) (TcalSat i y)
          (∑ m, rayTheta A ξ x v m • E x m a b z i) := by rw [hQuadS.2.2 i k y hyWk.1]
    _ = bundleForm (H k yk) ((G i k y).mulVec (TcalSat i y))
          ((G i k y).mulVec (∑ m, rayTheta A ξ x v m • E x m a b z i)) :=
          bundleForm_conj_p81 _ _ _ _
    _ = (c i k y)⁻¹ * bundleForm (H k yk) (Tcal k yk)
          (∑ m, rayTheta A ξ x v m • E x m a b z k) := by
          rw [hTcalSat_eq i k y hyWk]
          dsimp only [TcalLoc]
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec,
            hGeθ, bundleForm_smul_left_p81]
    _ = (c i k y)⁻¹ * skyKod φ α Q x v a b z k := by
          congr 1
          have hP := hxPairVc a b z k hInK.1 (by rw [hInK.2]; exact hyWk.2) v
          rwa [hInK.2] at hP
    _ = (c i k y)⁻¹ * (c i k y * skyKod φ α Q x v a b z i) := by rw [hKodCh]
    _ = skyKod φ α Q x v a b z i := by rw [← mul_assoc, inv_mul_cancel₀ hcNZ, one_mul]

private theorem contactDual_unique_p81
    (hClock : T_8_1_recovered_affine_clock) (hRecog : T_4_3_ray_recognition)
    (Λ : ℂ) (ι : Type) (hι : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT Λ S)
    (V₁ V₂ : ι → Set (Fin 5 → ℂ)) (Tcal₁ Tcal₂ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (h1 : IsContactDualTranslation S V₁ Tcal₁) (h2 : IsContactDualTranslation S V₂ Tcal₂) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 a b z₀) i →
        atlasCoord φ (Q 0 a b z₀) i ∈ V₁ i → atlasCoord φ (Q 0 a b z₀) i ∈ V₂ i →
        Tcal₁ i =ᶠ[𝓝 (atlasCoord φ (Q 0 a b z₀) i)] Tcal₂ i := by
  have hCov := central_sky_nhd_covered_p81 hClock hRecog Λ ι hι S hS
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  intro a b z₀ i hIn hy1 hy2
  obtain ⟨r₁, _, hr₁⟩ := h1.2.1
  obtain ⟨r₂, _, hr₂⟩ := h2.2.1
  obtain ⟨E, A, ιI, ξ, Hm, hFrBoth, _⟩ := hS.2.1
  have hFr : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x := by
    filter_upwards [hFrBoth] with x hx; exact hx.1
  have hPair1 := h1.2.2 E A ιI ξ Hm hFr
  have hPair2 := h2.2.2 E A ιI ξ Hm hFr
  have hSkyEv : ∀ᶠ x in 𝓝 (0 : MPt), IsSkyAt O φ α c Q x := hS.1.1.2.2.2
  let W₀ : Set MPt := {x |
    IsSkyAt O φ α c Q x ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ) (j : ι), AtlasInChart O (Q x a' b' z') j →
      atlasCoord φ (Q x a' b' z') j ∈ V₁ j → ∀ v : MPt,
        bundleForm (H j (atlasCoord φ (Q x a' b' z') j))
          (Tcal₁ j (atlasCoord φ (Q x a' b' z') j))
          (∑ k, rayTheta A ξ x v k • E x k a' b' z' j) =
        skyKod φ α Q x v a' b' z' j) ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ) (j : ι), AtlasInChart O (Q x a' b' z') j →
      atlasCoord φ (Q x a' b' z') j ∈ V₂ j → ∀ v : MPt,
        bundleForm (H j (atlasCoord φ (Q x a' b' z') j))
          (Tcal₂ j (atlasCoord φ (Q x a' b' z') j))
          (∑ k, rayTheta A ξ x v k • E x k a' b' z' j) =
        skyKod φ α Q x v a' b' z' j)}
  have hW₀ : W₀ ∈ 𝓝 (0 : MPt) := by
    filter_upwards [hSkyEv, hPair1, hPair2] with x hSky hP1 hP2
    exact ⟨hSky, hP1, hP2⟩
  have hCovY := hCov a b z₀ i hIn W₀ hW₀
  filter_upwards [(h1.1.1 i).1.mem_nhds hy1, (h2.1.1 i).1.mem_nhds hy2, hCovY]
    with y hyV1 hyV2 ⟨x, hxW₀, z, hInX, hCoordX⟩
  obtain ⟨hSkyX, hP1X, hP2X⟩ := hxW₀
  obtain ⟨v, hvNZ⟩ := exists_skyKod_ne_zero_of_isSkyAt_p81 hSkyX hInX
  have heq1 := hP1X a b z i hInX (by rwa [hCoordX]) v
  have heq2 := hP2X a b z i hInX (by rwa [hCoordX]) v
  rw [hCoordX] at heq1 heq2
  rw [(hr₁ i y hyV1).2, bundleForm_smul_left_p81] at heq1
  rw [(hr₂ i y hyV2).2, bundleForm_smul_left_p81] at heq2
  have hBne : bundleForm (H i y) (T i y) (∑ k, rayTheta A ξ x v k • E x k a b z i) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heq1
    exact hvNZ heq1.symm
  have hrEq : r₁ i y = r₂ i y := mul_right_cancel₀ hBne (heq1.trans heq2.symm)
  rw [(hr₁ i y hyV1).2, (hr₂ i y hyV2).2, hrEq]

/-! ### Part 6: Clause (3) — Calibrated contact-affine chart transitions -/

private theorem calibratedChartTransition_exists_p81
    (hClock : T_8_1_recovered_affine_clock)
    (hRecog : T_4_3_ray_recognition)
    (hAtlasChart : T_4_2_ray_atlas_chart)
    (hOsgood : T_holo_osgood)
    (Λ : ℂ) (ι : Type) (hι : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT Λ S)
    (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (hDual : IsContactDualTranslation S V Tcal) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i i' : ι),
        AtlasInChart O (Q 0 a b z₀) i → AtlasInChart O (Q 0 a b z₀) i' →
        atlasCoord φ (Q 0 a b z₀) i ∈ V i → atlasCoord φ (Q 0 a b z₀) i' ∈ V i' →
        ∃ Φ : P81SourceComparison,
          atlasCoord φ (Q 0 a b z₀) i ∈ Φ.ray.source ∧
          IsCalibratedChartTransition S V Tcal i i' Φ := by
  have hCov := central_sky_nhd_covered_p81 hClock hRecog Λ ι hι S hS
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  have hA : IsHoloAtlas 5 U O φ := hS.1.1.1
  have hC : IsHoloContact U O φ α c := hS.1.1.2.1
  obtain ⟨Whol, hWholMem, hHolQ⟩ := hS.1.1.2.2.1
  have hBnd : IsHoloBundle U O φ 6 G := hS.1.2.1
  have hQuad : IsBundleQuadForm U O φ G H := hS.1.2.2.1
  have hAff : IsAffineLineSubbundle U O φ G Y T := hS.1.2.2.2.2.1
  obtain ⟨r, hrDiff, hrProp⟩ := hDual.2.1
  intro a b z₀ i i' hInI hInI' hy₀V hy₀'V
  let y₀ := atlasCoord φ (Q 0 a b z₀) i
  let y₀' := atlasCoord φ (Q 0 a b z₀) i'
  have hOv : y₀ ∈ O i i' ∧ φ i i' y₀ = y₀' := atlasCoord_overlap_p81 hA hInI hInI'
  obtain ⟨E, A, ιI, ξ, Hm, hFrBoth, _⟩ := hS.2.1
  have hFr : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x := by
    filter_upwards [hFrBoth] with x hx; exact hx.1
  have hPairEv := hDual.2.2 E A ιI ξ Hm hFr
  have hSkyEv : ∀ᶠ x in 𝓝 (0 : MPt), IsSkyAt O φ α c Q x := hS.1.1.2.2.2
  let W₀ : Set MPt := {x | x ∈ Whol ∧ IsSkyAt O φ α c Q x ∧
    IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x ∧
    ∀ (a' b' : Bool) (z' : ℂ × ℂ) (j : ι), AtlasInChart O (Q x a' b' z') j →
      atlasCoord φ (Q x a' b' z') j ∈ V j → ∀ v : MPt,
        bundleForm (H j (atlasCoord φ (Q x a' b' z') j))
          (Tcal j (atlasCoord φ (Q x a' b' z') j))
          (∑ k, rayTheta A ξ x v k • E x k a' b' z' j) =
        skyKod φ α Q x v a' b' z' j}
  have hW₀ : W₀ ∈ 𝓝 (0 : MPt) := by
    filter_upwards [hWholMem, hSkyEv, hFr, hPairEv] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hφCont : ContinuousAt (φ i i') y₀ :=
    (hA.2.2.2.1 i i').continuousOn.continuousAt ((hA.2.1 i i').1.mem_nhds hOv.1)
  have hφInV' : ∀ᶠ y in 𝓝 y₀, φ i i' y ∈ V i' :=
    hφCont.eventually (by rw [hOv.2]; exact (hDual.1.1 i').1.mem_nhds hy₀'V)
  have hCovY := hCov a b z₀ i hInI W₀ hW₀
  have hTcalLawEv : ∀ᶠ y in 𝓝 y₀,
      (G i i' y).mulVec (Tcal i y) = (c i i' y)⁻¹ • Tcal i' (φ i i' y) := by
    filter_upwards [(hA.2.1 i i').1.mem_nhds hOv.1, (hDual.1.1 i).1.mem_nhds hy₀V, hφInV', hCovY]
      with y hyO hyV hy'V ⟨x, hxW₀, z, hInX, hCoordX⟩
    obtain ⟨hxWhol, hSkyX, hFrX, hPairX⟩ := hxW₀
    have hInX' : AtlasInChart O (Q x a b z) i' ∧ atlasCoord φ (Q x a b z) i' = φ i i' y := by
      have hSame : AtlasSame O φ (Q x a b z) (i, y) := ⟨hInX, hCoordX⟩
      have hTo : AtlasSame O φ (i, y) (i', φ i i' y) := ⟨hyO, rfl⟩
      have hTr := atlasSame_trans_p81 hA hSame hTo
      exact ⟨hTr.1, hTr.2⟩
    obtain ⟨_, cT, _, hGT, _⟩ := hAff.2.2 i i' y hyO
    have hri'NZ : r i' (φ i i' y) ≠ 0 := (hrProp i' (φ i i' y) hy'V).1
    let μ : ℂ := r i y * cT * (r i' (φ i i' y))⁻¹
    have hGmu : (G i i' y).mulVec (Tcal i y) = μ • Tcal i' (φ i i' y) := by
      rw [(hrProp i y hyV).2, (hrProp i' (φ i i' y) hy'V).2, Matrix.mulVec_smul, hGT,
        smul_smul, smul_smul]
      congr 1
      dsimp only [μ]
      field_simp [hri'NZ]
    obtain ⟨v, hvNZ⟩ := exists_skyKod_ne_zero_of_isSkyAt_p81 hSkyX hInX
    have hGeθ : (G i i' y).mulVec (∑ k, rayTheta A ξ x v k • E x k a b z i) =
        ∑ k, rayTheta A ξ x v k • E x k a b z i' := by
      rw [mulVec_finset_sum_p81]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul]
      congr 1
      have hSec := (hFrX.1 k).2.1 a b z i i' hInX hInX'.1
      rw [hCoordX] at hSec
      exact hSec.symm
    have hKodI := hPairX a b z i hInX (by rwa [hCoordX]) v
    have hKodI' := hPairX a b z i' hInX'.1 (by rwa [hInX'.2]) v
    rw [hCoordX] at hKodI
    rw [hInX'.2] at hKodI'
    have hKodChange : skyKod φ α Q x v a b z i' = c i i' y * skyKod φ α Q x v a b z i := by
      have hCh := skyKod_chart_change_p81 hAtlasChart hA hC hHolQ hxWhol hInX hInX'.1 v
      rwa [hCoordX] at hCh
    have hEqSc : skyKod φ α Q x v a b z i = μ * (c i i' y * skyKod φ α Q x v a b z i) := by
      calc skyKod φ α Q x v a b z i
          = bundleForm (H i y) (Tcal i y) (∑ k, rayTheta A ξ x v k • E x k a b z i) := hKodI.symm
        _ = bundleForm ((G i i' y).transpose * H i' (φ i i' y) * G i i' y) (Tcal i y)
              (∑ k, rayTheta A ξ x v k • E x k a b z i) := by rw [hQuad.2.2 i i' y hyO]
        _ = bundleForm (H i' (φ i i' y)) ((G i i' y).mulVec (Tcal i y))
              ((G i i' y).mulVec (∑ k, rayTheta A ξ x v k • E x k a b z i)) :=
              bundleForm_conj_p81 _ _ _ _
        _ = μ * bundleForm (H i' (φ i i' y)) (Tcal i' (φ i i' y))
              (∑ k, rayTheta A ξ x v k • E x k a b z i') := by
              rw [hGmu, hGeθ, bundleForm_smul_left_p81]
        _ = μ * skyKod φ α Q x v a b z i' := by rw [hKodI']
        _ = μ * (c i i' y * skyKod φ α Q x v a b z i) := by rw [hKodChange]
    have hμc : μ * c i i' y = 1 := by
      apply mul_right_cancel₀ hvNZ
      rw [one_mul, mul_assoc]
      exact hEqSc.symm
    have hcNZ : c i i' y ≠ 0 := lineBundle_ne_zero_p81 hA hC.1 hyO
    have hμEq : μ = (c i i' y)⁻¹ := by
      apply mul_right_cancel₀ hcNZ
      rw [hμc, inv_mul_cancel₀ hcNZ]
    rw [hGmu, hμEq]
  have hTcal'NZ : Tcal i' y₀' ≠ 0 := by
    rw [(hrProp i' y₀' hy₀'V).2]
    exact smul_ne_zero (hrProp i' y₀' hy₀'V).1 (hAff.2.1 i' y₀' ((hDual.1.1 i').2 hy₀'V))
  obtain ⟨s, hsNZ⟩ : ∃ s : Fin 6, Tcal i' y₀' s ≠ 0 := by
    by_contra h
    apply hTcal'NZ
    ext k
    by_contra hk
    exact h ⟨k, hk⟩
  have hTcal'Diff : DifferentiableOn ℂ (Tcal i') (V i') := by
    have hEq : Set.EqOn (Tcal i') (fun w => r i' w • T i' w) (V i') :=
      fun w hw => (hrProp i' w hw).2
    exact ((hrDiff i').smul ((hAff.1 i').2.mono (hDual.1.1 i').2)).congr hEq
  have hTcal'SCont : ContinuousAt (fun y => Tcal i' (φ i i' y) s) y₀ := by
    have hAt : ContinuousAt (fun w => Tcal i' w s) y₀' :=
      (continuous_apply s).continuousAt.comp
        ((hTcal'Diff y₀' hy₀'V).continuousWithinAt.continuousAt ((hDual.1.1 i').1.mem_nhds hy₀'V))
    exact hAt.comp_of_eq hφCont hOv.2
  have hTcal'SNE : ∀ᶠ y in 𝓝 y₀, Tcal i' (φ i i' y) s ≠ 0 :=
    hTcal'SCont.eventually_ne (by rw [hOv.2]; exact hsNZ)
  have hAllEv : ∀ᶠ y in 𝓝 y₀,
      y ∈ O i i' ∧ y ∈ V i ∧ φ i i' y ∈ V i' ∧ Tcal i' (φ i i' y) s ≠ 0 ∧
      (G i i' y).mulVec (Tcal i y) = (c i i' y)⁻¹ • Tcal i' (φ i i' y) := by
    filter_upwards [(hA.2.1 i i').1.mem_nhds hOv.1, (hDual.1.1 i).1.mem_nhds hy₀V,
      hφInV', hTcal'SNE, hTcalLawEv] with y h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨W, hWsub, hWopen, hy₀W⟩ := mem_nhds_iff.mp hAllEv
  let shift : P81RayChart → ℂ := fun y =>
    (((G i i' y).mulVec (Y i y)) s - Y i' (φ i i' y) s) / Tcal i' (φ i i' y) s
  have hShiftLaw : ∀ y ∈ W,
      (G i i' y).mulVec (Y i y) = Y i' (φ i i' y) + shift y • Tcal i' (φ i i' y) := by
    intro y hy
    obtain ⟨hyO, _, hy'V, hySNZ, _⟩ := hWsub hy
    obtain ⟨aY, _, _, _, hGY⟩ := hAff.2.2 i i' y hyO
    have hri'NZ : r i' (φ i i' y) ≠ 0 := (hrProp i' (φ i i' y) hy'V).1
    let u0 : ℂ := aY * (r i' (φ i i' y))⁻¹
    have hGYcal : (G i i' y).mulVec (Y i y) = Y i' (φ i i' y) + u0 • Tcal i' (φ i i' y) := by
      rw [hGY, (hrProp i' (φ i i' y) hy'V).2, smul_smul]
      congr 2
      dsimp only [u0]
      field_simp [hri'NZ]
    have hAtS : ((G i i' y).mulVec (Y i y)) s - Y i' (φ i i' y) s = u0 * Tcal i' (φ i i' y) s := by
      have h := congrFun hGYcal s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [h, add_sub_cancel_left]
    have hEqU : shift y = u0 := by
      dsimp only [shift]
      rw [hAtS, mul_div_cancel_right₀ _ hySNZ]
    rw [hEqU]
    exact hGYcal
  have hShiftDiff : DifferentiableOn ℂ shift W := by
    have hWsubO : W ⊆ O i i' := fun y hy => (hWsub hy).1
    have hWsubU : W ⊆ U i := fun y hy => (hA.2.1 i i').2 (hWsubO hy)
    have hMapsV' : Set.MapsTo (φ i i') W (V i') := fun y hy => (hWsub hy).2.2.1
    have hMapsU' : Set.MapsTo (φ i i') W (U i') := fun y hy => (hDual.1.1 i').2 (hMapsV' hy)
    have hφDiff : DifferentiableOn ℂ (φ i i') W := (hA.2.2.2.1 i i').mono hWsubO
    have hGYdiff : DifferentiableOn ℂ (fun y => ((G i i' y).mulVec (Y i y)) s) W :=
      differentiableOn_mulVec_coord_p81
        (fun a b => (hBnd.1 i i' a b).mono hWsubO)
        ((hAff.1 i).1.mono hWsubU) s
    have hY'diff : DifferentiableOn ℂ (fun y => Y i' (φ i i' y) s) W := by
      have hComp : DifferentiableOn ℂ (Y i' ∘ φ i i') W := (hAff.1 i').1.comp hφDiff hMapsU'
      exact fun y hy =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) s).differentiableAt.comp_differentiableWithinAt
          y (hComp y hy)
    have hTcal'Comp : DifferentiableOn ℂ (fun y => Tcal i' (φ i i' y) s) W := by
      have hComp : DifferentiableOn ℂ (Tcal i' ∘ φ i i') W := hTcal'Diff.comp hφDiff hMapsV'
      exact fun y hy =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) s).differentiableAt.comp_differentiableWithinAt
          y (hComp y hy)
    exact differentiableOn_div_p81 (hGYdiff.sub hY'diff) hTcal'Comp
      (fun y hy => (hWsub hy).2.2.2.1)
  let W' : Set P81RayChart := O i' i ∩ φ i' i ⁻¹' W
  have hW'open : IsOpen W' :=
    (hA.2.2.2.1 i' i).continuousOn.isOpen_inter_preimage (hA.2.1 i' i).1 hWopen
  let ray : OpenPartialHomeomorph P81RayChart P81RayChart :=
    { toFun := φ i i'
      invFun := φ i' i
      source := W
      target := W'
      map_source' := fun y hy =>
        ⟨hA.2.2.2.2.1 i i' (hWsub hy).1, by
          change φ i' i (φ i i' y) ∈ W
          rw [hA.2.2.2.2.2.1 i i' y (hWsub hy).1]
          exact hy⟩
      map_target' := fun _ hw => hw.2
      left_inv' := fun y hy => hA.2.2.2.2.2.1 i i' y (hWsub hy).1
      right_inv' := fun w hw => hA.2.2.2.2.2.1 i' i w hw.1
      open_source := hWopen
      open_target := hW'open
      continuousOn_toFun := (hA.2.2.2.1 i i').continuousOn.mono (fun y hy => (hWsub hy).1)
      continuousOn_invFun := (hA.2.2.2.1 i' i).continuousOn.mono Set.inter_subset_left }
  let Φ : P81SourceComparison := ⟨ray, c i i', shift⟩
  have hΦContact : Φ.IsContactAffine (α i) (α i') := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact holo_to_analytic_vec_p81 hOsgood hWopen ((hA.2.2.2.1 i i').mono fun y hy => (hWsub hy).1)
    · exact holo_to_analytic_vec_p81 hOsgood hW'open ((hA.2.2.2.1 i' i).mono Set.inter_subset_left)
    · exact hOsgood P81RayChart W (c i i') hWopen ((hC.1.1 i i').mono fun y hy => (hWsub hy).1)
    · exact hOsgood P81RayChart W shift hWopen hShiftDiff
    · exact fun y hy => lineBundle_ne_zero_p81 hA hC.1 (hWsub hy).1
    · exact fun y hy v => hC.2.2.2.2 i i' y (hWsub hy).1 v
  refine ⟨Φ, hy₀W, hΦContact, affine_analytic_of_contactAffine_p81 Φ (α i) (α i') hΦContact, ?_⟩
  intro y hy
  obtain ⟨hyO, hyV, hy'V, _, hyTcal⟩ := hWsub hy
  exact ⟨hyO, hyV, hy'V, rfl, rfl, hyTcal, hShiftLaw y hy⟩

/-! ### Part 7: Clause (4) — Proposition 8.1 contact-affine chart comparisons -/

private theorem prop81ChartComparison_exists_p81
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hClock : T_8_1_recovered_affine_clock)
    (hRecog : T_4_3_ray_recognition)
    (hContactSc : T_4_3_ray_contact_scalars)
    (hAtlasChart : T_4_2_ray_atlas_chart)
    (hOsgood : T_holo_osgood)
    (Λ : ℂ) (ι κ : Type) (hι : Fintype ι) (_hκ : Fintype κ)
    (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂) (hComp : IsRayComparisonT S₁ S₂ h)
    (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (hDual₁ : IsContactDualTranslation S₁ V₁ Tcal₁)
    (hDual₂ : IsContactDualTranslation S₂ V₂ Tcal₂) :
    match S₁, S₂, h with
    | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _),
      (_, O₂, φ₂, _, _, _, _, _, _, _, _),
      (_, V, V', f, _, _) =>
      ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ),
        AtlasInChart O₁ (Q₁ 0 a b z₀) i →
        let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
        y₀ ∈ V i → y₀ ∈ V₁ i →
        AtlasInChart O₂ (f (i, y₀)) j →
        atlasCoord φ₂ (f (i, y₀)) j ∈ V' j →
        atlasCoord φ₂ (f (i, y₀)) j ∈ V₂ j →
        ∃ A : P81SourceComparison,
          y₀ ∈ A.ray.source ∧
          IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A := by
  have hCov₁ := central_sky_nhd_covered_p81 hClock hRecog Λ ι hι S₁ hS₁
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  have hA₁ : IsHoloAtlas 5 U₁ O₁ φ₁ := hS₁.1.1.1
  have hC₁ : IsHoloContact U₁ O₁ φ₁ α₁ c₁ := hS₁.1.1.2.1
  have hAff₁ : IsAffineLineSubbundle U₁ O₁ φ₁ G₁ Y₁ T₁ := hS₁.1.2.2.2.2.1
  have hA₂ : IsHoloAtlas 5 U₂ O₂ φ₂ := hS₂.1.1.1
  have hC₂ : IsHoloContact U₂ O₂ φ₂ α₂ c₂ := hS₂.1.1.2.1
  have hAff₂ : IsAffineLineSubbundle U₂ O₂ φ₂ G₂ Y₂ T₂ := hS₂.1.2.2.2.2.1
  obtain ⟨r₁, _, hr₁Prop⟩ := hDual₁.2.1
  obtain ⟨r₂, hr₂Diff, hr₂Prop⟩ := hDual₂.2.1
  have hVNbhd : IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a b z, p = Q₁ 0 a b z} := hComp.2.2.2.1
  have hV'Nbhd : IsAtlasNbhd U₂ O₂ φ₂ V' {q | ∃ a b z, q = Q₂ 0 a b z} := hComp.2.2.2.2.1
  have hfMap : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f := hComp.2.2.2.2.2.1
  have hf'Map : IsAtlasMapOn O₂ φ₂ O₁ φ₁ V' f' := hComp.2.2.2.2.2.2.1
  have hInv₁ := hComp.2.2.2.2.2.2.2.1
  have hInv₂ := hComp.2.2.2.2.2.2.2.2.1
  have hContPull := hComp.2.2.2.2.2.2.2.2.2.1
  have hBdiffAll := hComp.2.2.2.2.2.2.2.2.2.2.2.1
  have hBpresAll := hComp.2.2.2.2.2.2.2.2.2.2.2.2.2
  intro a b z₀ i j hInI y₀ hy₀V hy₀V₁ hInJ hKy₀V' hKy₀V₂
  let D₁ : Set P81RayChart := {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) j}
  let D₂ : Set P81RayChart := {w | w ∈ V' j ∧ AtlasInChart O₁ (f' (j, w)) i}
  let K : P81RayChart → P81RayChart := fun y => atlasCoord φ₂ (f (i, y)) j
  let K' : P81RayChart → P81RayChart := fun w => atlasCoord φ₁ (f' (j, w)) i
  have hScal := hContactSc ι κ U₁ O₁ φ₁ α₁ c₁ U₂ O₂ φ₂ α₂ c₂ V f hA₁ hC₁ hA₂ hC₂
    hVNbhd.1 hfMap hContPull i j
  have hD₁Open : IsOpen D₁ := hScal.1
  obtain ⟨d, hdDiff, hdProp, _⟩ := hScal.2
  have hKDiff : DifferentiableOn ℂ K D₁ := by
    intro y hy
    obtain ⟨j₀, hj₀Hol⟩ := hfMap.2 (i, y) hy.1
    exact (hAtlasChart P81RayChart κ 5 U₂ O₂ φ₂ (fun w => f (i, w)) y j j₀ hA₂ hj₀Hol hy.2).1.2.differentiableWithinAt
  have hD₂Open : IsOpen D₂ := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨i₀, hi₀Hol⟩ := hf'Map.2 (j, w) hw.1
    have hHolI := (hAtlasChart P81RayChart ι 5 U₁ O₁ φ₁ (fun x => f' (j, x)) w i i₀ hA₁ hi₀Hol hw.2).1
    filter_upwards [(hV'Nbhd.1 j).1.mem_nhds hw.1, hHolI.1] with w' hw'1 hw'2
    exact ⟨hw'1, hw'2⟩
  have hK'Diff : DifferentiableOn ℂ K' D₂ := by
    intro w hw
    obtain ⟨i₀, hi₀Hol⟩ := hf'Map.2 (j, w) hw.1
    exact (hAtlasChart P81RayChart ι 5 U₁ O₁ φ₁ (fun x => f' (j, x)) w i i₀ hA₁ hi₀Hol hw.2).1.2.differentiableWithinAt
  have hLeftInv : ∀ y ∈ D₁, K y ∈ V' j → K y ∈ D₂ ∧ K' (K y) = y := by
    intro y hy hKyV'
    have hMapsTo : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (i, y) (j, K y) :=
      ⟨(i, y), atlasSame_refl_p81 hA₁ ((hVNbhd.1 i).2 hy.1), hy.1, ⟨hy.2, rfl⟩⟩
    obtain ⟨q₀, hSameQ, hq₀V', hSameF'⟩ := hInv₁ (i, y) (j, K y) hMapsTo
    have hF'Eq : AtlasSame O₁ φ₁ (f' (j, K y)) (f' q₀) := hf'Map.1 (j, K y) q₀ hKyV' hq₀V' hSameQ
    have hAll := atlasSame_trans_p81 hA₁ hF'Eq hSameF'
    exact ⟨⟨hKyV', hAll.1⟩, hAll.2⟩
  have hRightInv : ∀ w ∈ D₂, K' w ∈ V i → K' w ∈ D₁ ∧ K (K' w) = w := by
    intro w hw hK'wV
    have hMapsTo : AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' (j, w) (i, K' w) :=
      ⟨(j, w), atlasSame_refl_p81 hA₂ ((hV'Nbhd.1 j).2 hw.1), hw.1, ⟨hw.2, rfl⟩⟩
    obtain ⟨p₀, hSameP, hp₀V, hSameF⟩ := hInv₂ (i, K' w) (j, w) hMapsTo
    have hFEq : AtlasSame O₂ φ₂ (f (i, K' w)) (f p₀) := hfMap.1 (i, K' w) p₀ hK'wV hp₀V hSameP
    have hAll := atlasSame_trans_p81 hA₂ hFEq hSameF
    exact ⟨⟨hK'wV, hAll.1⟩, hAll.2⟩
  obtain ⟨E₁, A₁, ιI₁, ξ₁, Hm₁, hFr₁Both, _⟩ := hS₁.2.1
  obtain ⟨E₂, A₂, ιI₂, ξ₂, Hm₂, hFr₂Both, _⟩ := hS₂.2.1
  have hFr₁ : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₁ φ₁ Q₁ G₁ H₁ I₁ Y₁ T₁ E₁ A₁ ιI₁ ξ₁ Hm₁ x := by
    filter_upwards [hFr₁Both] with x hx; exact hx.1
  have hFr₂ : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂ E₂ A₂ ιI₂ ξ₂ Hm₂ x := by
    filter_upwards [hFr₂Both] with x hx; exact hx.1
  have hPair₁ := hDual₁.2.2 E₁ A₁ ιI₁ ξ₁ Hm₁ hFr₁
  have hPair₂ := hDual₂.2.2 E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₂
  have hPair₂Pull : ∀ᶠ x in 𝓝 (0 : MPt),
      ∀ (a' b' : Bool) (z' : ℂ × ℂ) (j' : κ), AtlasInChart O₂ (Q₂ (ψ x) a' b' z') j' →
        atlasCoord φ₂ (Q₂ (ψ x) a' b' z') j' ∈ V₂ j' → ∀ v : MPt,
          bundleForm (H₂ j' (atlasCoord φ₂ (Q₂ (ψ x) a' b' z') j'))
            (Tcal₂ j' (atlasCoord φ₂ (Q₂ (ψ x) a' b' z') j'))
            (∑ k, rayTheta A₂ ξ₂ (ψ x) v k • E₂ (ψ x) k a' b' z' j') =
          skyKod φ₂ α₂ Q₂ (ψ x) v a' b' z' j' :=
    hComp.1.continuousAt.eventually (by rw [hComp.2.1]; exact hPair₂)
  have hPullIJ := hPull.2 Λ ι κ _ _ _ hS₁ hS₂ hComp E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂
    hFr₁ hFr₂ i j d (fun y hy1 hy2 => hdProp y ⟨hy1, hy2⟩)
  let W₀ : Set MPt := {x |
    IsSkyAt O₁ φ₁ α₁ c₁ Q₁ x ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ) (i' : ι), AtlasInChart O₁ (Q₁ x a' b' z') i' →
      atlasCoord φ₁ (Q₁ x a' b' z') i' ∈ V₁ i' → ∀ v : MPt,
        bundleForm (H₁ i' (atlasCoord φ₁ (Q₁ x a' b' z') i'))
          (Tcal₁ i' (atlasCoord φ₁ (Q₁ x a' b' z') i'))
          (∑ k, rayTheta A₁ ξ₁ x v k • E₁ x k a' b' z' i') =
        skyKod φ₁ α₁ Q₁ x v a' b' z' i') ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ) (j' : κ), AtlasInChart O₂ (Q₂ (ψ x) a' b' z') j' →
      atlasCoord φ₂ (Q₂ (ψ x) a' b' z') j' ∈ V₂ j' → ∀ v : MPt,
        bundleForm (H₂ j' (atlasCoord φ₂ (Q₂ (ψ x) a' b' z') j'))
          (Tcal₂ j' (atlasCoord φ₂ (Q₂ (ψ x) a' b' z') j'))
          (∑ k, rayTheta A₂ ξ₂ (ψ x) v k • E₂ (ψ x) k a' b' z' j') =
        skyKod φ₂ α₂ Q₂ (ψ x) v a' b' z' j') ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O₁ (Q₁ x a' b' z') i →
      atlasCoord φ₁ (Q₁ x a' b' z') i ∈ V i →
      AtlasInChart O₂ (f (i, atlasCoord φ₁ (Q₁ x a' b' z') i)) j →
      ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
        AtlasSame O₂ φ₂ (f (i, atlasCoord φ₁ (Q₁ x a' b' z') i)) (Q₂ (ψ x) a'' b'' z'') ∧
        AtlasInChart O₂ (Q₂ (ψ x) a'' b'' z'') j ∧
        (B i j (atlasCoord φ₁ (Q₁ x a' b' z') i)).mulVec (∑ k, ξ₁ x k • E₁ x k a' b' z' i) =
          (∑ k, ξ₂ (ψ x) k • E₂ (ψ x) k a'' b'' z'' j) ∧
        (∀ v : MPt,
          (B i j (atlasCoord φ₁ (Q₁ x a' b' z') i)).mulVec
              (∑ k, rayTheta A₁ ξ₁ x v k • E₁ x k a' b' z' i) =
            (∑ k, rayTheta A₂ ξ₂ (ψ x) (fderiv ℂ ψ x v) k • E₂ (ψ x) k a'' b'' z'' j)) ∧
        ∀ v : MPt,
          skyKod φ₂ α₂ Q₂ (ψ x) (fderiv ℂ ψ x v) a'' b'' z'' j =
            d (atlasCoord φ₁ (Q₁ x a' b' z') i) * skyKod φ₁ α₁ Q₁ x v a' b' z' i)}
  have hW₀ : W₀ ∈ 𝓝 (0 : MPt) := by
    filter_upwards [hS₁.1.1.2.2.2, hPair₁, hPair₂Pull, hPullIJ] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hy₀D₁ : y₀ ∈ D₁ := ⟨hy₀V, hInJ⟩
  have hKCont : ContinuousAt K y₀ :=
    (hKDiff y₀ hy₀D₁).continuousWithinAt.continuousAt (hD₁Open.mem_nhds hy₀D₁)
  have hKInV' : ∀ᶠ y in 𝓝 y₀, K y ∈ V' j :=
    hKCont.eventually ((hV'Nbhd.1 j).1.mem_nhds hKy₀V')
  have hKInV₂ : ∀ᶠ y in 𝓝 y₀, K y ∈ V₂ j :=
    hKCont.eventually ((hDual₂.1.1 j).1.mem_nhds hKy₀V₂)
  have hCovY := hCov₁ a b z₀ i hInI W₀ hW₀
  have hBTcalEv : ∀ᶠ y in 𝓝 y₀,
      (B i j y).mulVec (Tcal₁ i y) = (d y)⁻¹ • Tcal₂ j (K y) := by
    filter_upwards [hD₁Open.mem_nhds hy₀D₁, (hDual₁.1.1 i).1.mem_nhds hy₀V₁, hKInV₂, hCovY]
      with y hyD₁ hyV₁ hyKV₂ ⟨x, hxW₀, z, hInX, hCoordX⟩
    obtain ⟨hSkyX, hP1X, hP2X, hPullX⟩ := hxW₀
    obtain ⟨a', b', z', hSameF, hInJ', _, hPushTheta, hPushKod⟩ :=
      hPullX a b z hInX (by rw [hCoordX]; exact hyD₁.1) (by rw [hCoordX]; exact hyD₁.2)
    rw [hCoordX] at hSameF hPushTheta hPushKod
    have hCoord₂ : atlasCoord φ₂ (Q₂ (ψ x) a' b' z') j = K y :=
      (atlasInChart_of_atlasSame_p81 hA₂ hSameF hInJ').2.symm
    obtain ⟨eB, _, hBT⟩ := (hBpresAll i j y hyD₁.1 hyD₁.2).2.2.2.1
    have hr₂NZ : r₂ j (K y) ≠ 0 := (hr₂Prop j (K y) hyKV₂).1
    let μ : ℂ := r₁ i y * eB * (r₂ j (K y))⁻¹
    have hBmu : (B i j y).mulVec (Tcal₁ i y) = μ • Tcal₂ j (K y) := by
      rw [(hr₁Prop i y hyV₁).2, (hr₂Prop j (K y) hyKV₂).2, Matrix.mulVec_smul, hBT,
        smul_smul, smul_smul]
      congr 1
      dsimp only [μ]
      field_simp [hr₂NZ]
    obtain ⟨v, hvNZ⟩ := exists_skyKod_ne_zero_of_isSkyAt_p81 hSkyX hInX
    have hK1 := hP1X a b z i hInX (by rwa [hCoordX]) v
    have hK2 := hP2X a' b' z' j hInJ' (by rwa [hCoord₂]) (fderiv ℂ ψ x v)
    rw [hCoordX] at hK1
    rw [hCoord₂] at hK2
    have hHconj : (B i j y).transpose * H₂ j (K y) * B i j y = H₁ i y :=
      (hBpresAll i j y hyD₁.1 hyD₁.2).1
    have hEqSc : skyKod φ₁ α₁ Q₁ x v a b z i = μ * (d y * skyKod φ₁ α₁ Q₁ x v a b z i) := by
      calc skyKod φ₁ α₁ Q₁ x v a b z i
          = bundleForm (H₁ i y) (Tcal₁ i y) (∑ k, rayTheta A₁ ξ₁ x v k • E₁ x k a b z i) :=
              hK1.symm
        _ = bundleForm ((B i j y).transpose * H₂ j (K y) * B i j y) (Tcal₁ i y)
              (∑ k, rayTheta A₁ ξ₁ x v k • E₁ x k a b z i) := by rw [hHconj]
        _ = bundleForm (H₂ j (K y)) ((B i j y).mulVec (Tcal₁ i y))
              ((B i j y).mulVec (∑ k, rayTheta A₁ ξ₁ x v k • E₁ x k a b z i)) :=
              bundleForm_conj_p81 _ _ _ _
        _ = μ * bundleForm (H₂ j (K y)) (Tcal₂ j (K y))
              (∑ k, rayTheta A₂ ξ₂ (ψ x) (fderiv ℂ ψ x v) k • E₂ (ψ x) k a' b' z' j) := by
              rw [hBmu, hPushTheta v, bundleForm_smul_left_p81]
        _ = μ * skyKod φ₂ α₂ Q₂ (ψ x) (fderiv ℂ ψ x v) a' b' z' j := by rw [hK2]
        _ = μ * (d y * skyKod φ₁ α₁ Q₁ x v a b z i) := by rw [hPushKod v]
    have hμd : μ * d y = 1 := by
      apply mul_right_cancel₀ hvNZ
      rw [one_mul, mul_assoc]
      exact hEqSc.symm
    have hdNZ : d y ≠ 0 := (hdProp y hyD₁).1
    have hμEq : μ = (d y)⁻¹ := by
      apply mul_right_cancel₀ hdNZ
      rw [hμd, inv_mul_cancel₀ hdNZ]
    rw [hBmu, hμEq]
  have hTcal₂NZ : Tcal₂ j (K y₀) ≠ 0 := by
    rw [(hr₂Prop j (K y₀) hKy₀V₂).2]
    exact smul_ne_zero (hr₂Prop j (K y₀) hKy₀V₂).1
      (hAff₂.2.1 j (K y₀) ((hDual₂.1.1 j).2 hKy₀V₂))
  obtain ⟨s, hsNZ⟩ : ∃ s : Fin 6, Tcal₂ j (K y₀) s ≠ 0 := by
    by_contra h
    apply hTcal₂NZ
    ext k
    by_contra hk
    exact h ⟨k, hk⟩
  have hTcal₂Diff : DifferentiableOn ℂ (Tcal₂ j) (V₂ j) := by
    have hEq : Set.EqOn (Tcal₂ j) (fun w => r₂ j w • T₂ j w) (V₂ j) :=
      fun w hw => (hr₂Prop j w hw).2
    exact ((hr₂Diff j).smul ((hAff₂.1 j).2.mono (hDual₂.1.1 j).2)).congr hEq
  have hTcal₂SCont : ContinuousAt (fun y => Tcal₂ j (K y) s) y₀ := by
    have hAt : ContinuousAt (fun w => Tcal₂ j w s) (K y₀) :=
      (continuous_apply s).continuousAt.comp
        ((hTcal₂Diff (K y₀) hKy₀V₂).continuousWithinAt.continuousAt
          ((hDual₂.1.1 j).1.mem_nhds hKy₀V₂))
    show ContinuousAt ((fun w => Tcal₂ j w s) ∘ K) y₀
    exact hAt.comp hKCont
  have hTcal₂SNE : ∀ᶠ y in 𝓝 y₀, Tcal₂ j (K y) s ≠ 0 := hTcal₂SCont.eventually_ne hsNZ
  have hAllEv : ∀ᶠ y in 𝓝 y₀,
      y ∈ D₁ ∧ y ∈ V₁ i ∧ K y ∈ V' j ∧ K y ∈ V₂ j ∧ Tcal₂ j (K y) s ≠ 0 ∧
      (B i j y).mulVec (Tcal₁ i y) = (d y)⁻¹ • Tcal₂ j (K y) := by
    filter_upwards [hD₁Open.mem_nhds hy₀D₁, (hDual₁.1.1 i).1.mem_nhds hy₀V₁,
      hKInV', hKInV₂, hTcal₂SNE, hBTcalEv] with y h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨W₁, hW₁sub, hW₁open, hy₀W₁⟩ := mem_nhds_iff.mp hAllEv
  let u : P81RayChart → ℂ := fun y =>
    (((B i j y).mulVec (Y₁ i y)) s - Y₂ j (K y) s) / Tcal₂ j (K y) s
  have hShiftLaw : ∀ y ∈ W₁,
      (B i j y).mulVec (Y₁ i y) = Y₂ j (K y) + u y • Tcal₂ j (K y) := by
    intro y hy
    obtain ⟨hyD₁, _, _, hyKV₂, hySNZ, _⟩ := hW₁sub hy
    obtain ⟨tB, hBY⟩ := (hBpresAll i j y hyD₁.1 hyD₁.2).2.2.2.2
    have hr₂NZ : r₂ j (K y) ≠ 0 := (hr₂Prop j (K y) hyKV₂).1
    let u0 : ℂ := tB * (r₂ j (K y))⁻¹
    have hBYcal : (B i j y).mulVec (Y₁ i y) = Y₂ j (K y) + u0 • Tcal₂ j (K y) := by
      rw [hBY, (hr₂Prop j (K y) hyKV₂).2, smul_smul]
      congr 2
      dsimp only [u0]
      field_simp [hr₂NZ]
    have hAtS : ((B i j y).mulVec (Y₁ i y)) s - Y₂ j (K y) s = u0 * Tcal₂ j (K y) s := by
      have h := congrFun hBYcal s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [h, add_sub_cancel_left]
    have hEqU : u y = u0 := by
      dsimp only [u]
      rw [hAtS, mul_div_cancel_right₀ _ hySNZ]
    rw [hEqU]
    exact hBYcal
  have huDiff : DifferentiableOn ℂ u W₁ := by
    have hW₁subD₁ : W₁ ⊆ D₁ := fun y hy => (hW₁sub hy).1
    have hW₁subU₁ : W₁ ⊆ U₁ i := fun y hy => (hVNbhd.1 i).2 (hW₁subD₁ hy).1
    have hMapsV₂ : Set.MapsTo K W₁ (V₂ j) := fun y hy => (hW₁sub hy).2.2.2.1
    have hMapsU₂ : Set.MapsTo K W₁ (U₂ j) := fun y hy => (hDual₂.1.1 j).2 (hMapsV₂ hy)
    have hKW₁ : DifferentiableOn ℂ K W₁ := hKDiff.mono hW₁subD₁
    have hBYdiff : DifferentiableOn ℂ (fun y => ((B i j y).mulVec (Y₁ i y)) s) W₁ :=
      differentiableOn_mulVec_coord_p81
        (fun a b => (hBdiffAll i j a b).mono hW₁subD₁)
        ((hAff₁.1 i).1.mono hW₁subU₁) s
    have hY₂diff : DifferentiableOn ℂ (fun y => Y₂ j (K y) s) W₁ := by
      have hComp : DifferentiableOn ℂ (Y₂ j ∘ K) W₁ := (hAff₂.1 j).1.comp hKW₁ hMapsU₂
      exact fun y hy =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) s).differentiableAt.comp_differentiableWithinAt
          y (hComp y hy)
    have hTcal₂Comp : DifferentiableOn ℂ (fun y => Tcal₂ j (K y) s) W₁ := by
      have hComp : DifferentiableOn ℂ (Tcal₂ j ∘ K) W₁ := hTcal₂Diff.comp hKW₁ hMapsV₂
      exact fun y hy =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) s).differentiableAt.comp_differentiableWithinAt
          y (hComp y hy)
    exact differentiableOn_div_p81 (hBYdiff.sub hY₂diff) hTcal₂Comp
      (fun y hy => (hW₁sub hy).2.2.2.2.1)
  let W₂ : Set P81RayChart := D₂ ∩ K' ⁻¹' W₁
  have hW₂open : IsOpen W₂ := hK'Diff.continuousOn.isOpen_inter_preimage hD₂Open hW₁open
  let ray : OpenPartialHomeomorph P81RayChart P81RayChart :=
    { toFun := K
      invFun := K'
      source := W₁
      target := W₂
      map_source' := fun y hy => by
        have hInv := hLeftInv y (hW₁sub hy).1 (hW₁sub hy).2.2.1
        exact ⟨hInv.1, by change K' (K y) ∈ W₁; rw [hInv.2]; exact hy⟩
      map_target' := fun _ hw => hw.2
      left_inv' := fun y hy => (hLeftInv y (hW₁sub hy).1 (hW₁sub hy).2.2.1).2
      right_inv' := fun w hw => (hRightInv w hw.1 (hW₁sub hw.2).1.1).2
      open_source := hW₁open
      open_target := hW₂open
      continuousOn_toFun := hKDiff.continuousOn.mono (fun y hy => (hW₁sub hy).1)
      continuousOn_invFun := hK'Diff.continuousOn.mono Set.inter_subset_left }
  let A : P81SourceComparison := ⟨ray, d, u⟩
  have hAContact : A.IsContactAffine (α₁ i) (α₂ j) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact holo_to_analytic_vec_p81 hOsgood hW₁open (hKDiff.mono fun y hy => (hW₁sub hy).1)
    · exact holo_to_analytic_vec_p81 hOsgood hW₂open (hK'Diff.mono Set.inter_subset_left)
    · exact hOsgood P81RayChart W₁ d hW₁open (hdDiff.mono fun y hy => (hW₁sub hy).1)
    · exact hOsgood P81RayChart W₁ u hW₁open huDiff
    · exact fun y hy => (hdProp y (hW₁sub hy).1).1
    · exact fun y hy w => (hdProp y (hW₁sub hy).1).2 w
  refine ⟨A, hy₀W₁, hAContact, affine_analytic_of_contactAffine_p81 A (α₁ i) (α₂ j) hAContact,
    ?_, ?_⟩
  · intro y hy
    obtain ⟨hyD₁, hyV₁, hyKV', hyKV₂, _, hyBTcal⟩ := hW₁sub hy
    have hPres := hBpresAll i j y hyD₁.1 hyD₁.2
    have hIquad : bundleForm (H₁ i y) (I₁ i y) (I₁ i y) =
        bundleForm (H₂ j (K y)) (I₂ j (K y)) (I₂ j (K y)) := by
      rw [← hPres.1, bundleForm_conj_p81, hPres.2.2.1]
    exact ⟨hyD₁.1, hyV₁, hyD₁.2, rfl, hyKV', hyKV₂, hPres.2.2.1, hIquad, hyBTcal, hShiftLaw y hy⟩
  · intro E₁' A₁' ιI₁' ξ₁' Hm₁' E₂' A₂' ιI₂' ξ₂' Hm₂' hFr₁' hFr₂'
    have hPull' := hPull.2 Λ ι κ _ _ _ hS₁ hS₂ hComp E₁' A₁' ιI₁' ξ₁' Hm₁' E₂' A₂' ιI₂' ξ₂' Hm₂'
      hFr₁' hFr₂' i j d (fun y hy1 hy2 => hdProp y ⟨hy1, hy2⟩)
    filter_upwards [hPull'] with x hx a' b' z' hInX hyW₁
    obtain ⟨hyD₁, _, _, _, hySNZ, hyBTcal⟩ := hW₁sub hyW₁
    obtain ⟨a'', b'', z'', hSameF, hInJ', hPushX, _, _⟩ :=
      hx a' b' z' hInX hyD₁.1 hyD₁.2
    refine ⟨a'', b'', z'', hSameF, hInJ', ?_⟩
    intro τ₁ τ₂ hX₁ hX₂
    let y := atlasCoord φ₁ (Q₁ x a' b' z') i
    have hBapply : Y₂ j (K y) + τ₂ • Tcal₂ j (K y) =
        Y₂ j (K y) + ((d y)⁻¹ * τ₁ + u y) • Tcal₂ j (K y) := by
      calc Y₂ j (K y) + τ₂ • Tcal₂ j (K y)
          = ∑ k, ξ₂' (ψ x) k • E₂' (ψ x) k a'' b'' z'' j := hX₂.symm
        _ = (B i j y).mulVec (∑ k, ξ₁' x k • E₁' x k a' b' z' i) := hPushX.symm
        _ = (B i j y).mulVec (Y₁ i y + τ₁ • Tcal₁ i y) := by rw [hX₁]
        _ = (B i j y).mulVec (Y₁ i y) + τ₁ • (B i j y).mulVec (Tcal₁ i y) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        _ = (Y₂ j (K y) + u y • Tcal₂ j (K y)) + τ₁ • ((d y)⁻¹ • Tcal₂ j (K y)) := by
              rw [hShiftLaw y hyW₁, hyBTcal]
        _ = Y₂ j (K y) + ((d y)⁻¹ * τ₁ + u y) • Tcal₂ j (K y) := by
              rw [smul_smul, add_assoc, ← add_smul]
              congr 2
              ring
    have hVecEq : τ₂ • Tcal₂ j (K y) = ((d y)⁻¹ * τ₁ + u y) • Tcal₂ j (K y) :=
      add_left_cancel hBapply
    have hAtS := congrFun hVecEq s
    simp only [Pi.smul_apply, smul_eq_mul] at hAtS
    have hτEq : τ₂ = (d y)⁻¹ * τ₁ + u y := mul_right_cancel₀ hySNZ hAtS
    apply Prod.ext
    · rfl
    · exact hτEq.symm

/-! ### Part 8: Main theorem `S_8_1_contact_dual_calibration_v1_v1` -/

/-- Proof of `T_8_1_contact_dual_calibration_v1` from `T_8_1_comparison_frame_pullback_v1` and
closed Section 4.2, 4.3, and 8.1 theorem cards. -/
theorem S_8_1_contact_dual_calibration_v1_v1
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hClock : T_8_1_recovered_affine_clock)
    (hRecog : T_4_3_ray_recognition)
    (hContactSc : T_4_3_ray_contact_scalars)
    (hCanon : T_4_2_ray_canonical)
    (hSkyInc : T_4_2_sky_incidence_core)
    (hBundle : T_4_2_tractor_bundle_core)
    (hFrame : T_4_2_ray_frame_core)
    (hTwistSec : T_4_2_ray_twist_section)
    (hNormal : T_4_2_tractor_normal_core)
    (hRulings : T_4_2_ray_rulings)
    (hBranch : T_4_2_sky_branch)
    (hKod : T_4_2_sky_kodaira)
    (hTwist : T_4_2_sky_twist)
    (hTransTheta : T_4_2_ray_transition_theta)
    (hTransNull : T_4_2_tractor_transport_null)
    (hFrameMat : T_4_2_tractor_frame_matrix)
    (hAtlasChart : T_4_2_ray_atlas_chart)
    (hOsgood : T_holo_osgood) :
    T_8_1_contact_dual_calibration_v1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun Λ ι hι S hS => central_sky_nhd_covered_p81 hClock hRecog Λ ι hι S hS
  · intro Λ ι hι S hS
    refine ⟨contactDual_exists_p81 hPull hRecog hContactSc hAtlasChart hCanon hSkyInc hBundle
        hFrame hTwistSec hNormal hRulings hBranch hKod hTwist hTransTheta hTransNull hFrameMat
        Λ ι hι S hS,
      fun V₁ V₂ Tcal₁ Tcal₂ h1 h2 =>
        contactDual_unique_p81 hClock hRecog Λ ι hι S hS V₁ V₂ Tcal₁ Tcal₂ h1 h2⟩
  · exact fun Λ ι hι S hS V Tcal hDual =>
      calibratedChartTransition_exists_p81 hClock hRecog hAtlasChart hOsgood Λ ι hι S hS V Tcal
        hDual
  · exact fun Λ ι κ hι hκ S₁ S₂ h hS₁ hS₂ hComp V₁ Tcal₁ V₂ Tcal₂ hDual₁ hDual₂ =>
      prop81ChartComparison_exists_p81 hPull hClock hRecog hContactSc hAtlasChart hOsgood
        Λ ι κ hι hκ S₁ S₂ h hS₁ hS₂ hComp V₁ Tcal₁ V₂ Tcal₂ hDual₁ hDual₂

end ProjectiveTwistorEinsteinGerms.Cards

end
